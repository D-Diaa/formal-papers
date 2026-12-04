module

public import PaperLib.Order.LinearOrder.Condensation.Basic
public import PaperLib.Order.LinearOrder.Scattered.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Basic

import PaperLib.Order.Hom.SigmaLex
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.OrderIso
import Mathlib.Order.SuccPred.Limit
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Scattered Linear Orders and the Finite-Interval Hausdorff Condensation Tower

This module formalizes Rosenstein's theory of scattered linear orders (`IsScatteredLinearOrder`),
the finite-interval condensation operator (`condenseStep`), and the transfinite Hausdorff
condensation tower (`hausdorffTowerCondensation`) culminating in Hausdorff's characterization of
scattered linear orders via quotient collapse and dense-quotient Cantor embeddings.

## Main declarations

1. **`IsScatteredLinearOrder` and Rosenstein closure theorems**:
   - `PaperLib.Order.LinearOrder.ScatteredCondensationTower.IsScatteredLinearOrder`
     (`IsEmpty (ℚ ↪o L)`), with `isScatteredLinearOrder_def`, `isScatteredLinearOrder_iff`,
     `isScatteredLinearOrder_iff_orderIsScattered`,
     `isScatteredLinearOrder_iff_forall_nontrivial_not_denselyOrdered`, and
     `isScatteredLinearOrder_tfae`.
   - Closure under order embeddings, subtypes, order isomorphisms, order duals, well-founded `<`
     and `>` orders, finite orders, lexicographic sums (`Σₗ`), binary lexicographic sums (`⊕ₗ`),
     lexicographic products (`×ₗ`), and binary unions (`s ∪ t`).
2. **Finite-interval condensation `~_F` and the condensation step operator**:
   - `PaperLib.Order.LinearOrder.ScatteredCondensationTower.FiniteIntervalRel`,
     `PaperLib.Order.LinearOrder.ScatteredCondensationTower.finiteBlockCondensation`,
     `PaperLib.Order.LinearOrder.ScatteredCondensationTower.FiniteBlockQuotient`,
     `PaperLib.Order.LinearOrder.ScatteredCondensationTower.eqCondensation`, and
     `PaperLib.Order.LinearOrder.ScatteredCondensationTower.condenseStep`.
   - Fixed-point criterion `condenseStep_eq_self_iff_denselyOrdered` characterizing
     `condenseStep c = c ↔ DenselyOrdered c.Quotient`.
3. **Transfinite Hausdorff condensation tower and Hausdorff's Theorem**:
   - `PaperLib.Order.LinearOrder.ScatteredCondensationTower.hausdorffTowerCondensation` via
     `Ordinal.limitRecOn`, recursion laws (`_zero`, `_one`, `_succ`, `_limit`), monotonicity,
     interval/fiber scatteredness, stabilization (`exists_hausdorffTowerCondensation_fixedPoint`),
     Cantor embedding from any nontrivial fixed point
     (`nonempty_rat_orderEmbedding_of_fixedPoint_nontrivial`), Hausdorff condensation rank
     `hausdorffCondensationRank`, and the main theorem
     `finiteBlockCondensation_iteratedHausdorff_rank`.
4. **Concrete rank computations and collapse examples**:
   - `int_hausdorffCondensationRank` (`ℤ`, rank `1`),
   - `intProdLexInt_hausdorffCondensationRank` (`ℤ ×ₗ ℤ`, rank `2`),
   - `ratProdLexInt_hausdorffCondensationRank` (`ℚ ×ₗ ℤ`, rank `1`, non-scattered with quotient
     `≃o ℚ`), and
   - `omega1_hausdorffTower_collapse` (uncountable well-order
     `(Ordinal.omega 1 : Ordinal.{0}).ToType`).

All proofs in this module rely only on standard Lean axioms.

## References

* Felix Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Mathematische Annalen (1908),
  DOI: `10.1007/bf01451165`.
* Joseph G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics **98**, Academic Press,
  New York (1982), DOI: `10.1016/s0079-8169(08)x6040-4`.
* Roland Fraïssé, *Theory of Relations*, Studies in Logic and the Foundations of Mathematics
  **118**, North-Holland, Amsterdam (1986).
-/

namespace PaperLib.Order.LinearOrder.ScatteredCondensationTower

open Cardinal
open scoped Ordinal

universe u v w

public section

/-! ### Section 1: `IsScatteredLinearOrder` and Rosenstein Closure Theorems -/

/-- A linear order `L` is scattered if it admits no order embedding of `ℚ`. -/
@[expose]
def IsScatteredLinearOrder (L : Type*) [LinearOrder L] : Prop :=
  IsEmpty (ℚ ↪o L)

/-- Definitional expansion of `IsScatteredLinearOrder`. -/
@[grind =]
theorem isScatteredLinearOrder_def (L : Type*) [LinearOrder L] :
    IsScatteredLinearOrder L = IsEmpty (ℚ ↪o L) :=
  rfl

/-- Characterization of `IsScatteredLinearOrder` via `IsEmpty (ℚ ↪o L)`. -/
@[simp, grind =]
theorem isScatteredLinearOrder_iff (L : Type*) [LinearOrder L] :
    IsScatteredLinearOrder L ↔ IsEmpty (ℚ ↪o L) :=
  Iff.rfl

/-- Equivalence between `IsScatteredLinearOrder L` and `PaperLib.Order.IsScattered L`. -/
@[grind =]
theorem isScatteredLinearOrder_iff_orderIsScattered (L : Type*) [LinearOrder L] :
    IsScatteredLinearOrder L ↔ Order.IsScattered L :=
  (Order.isScattered_def L).symm

/-- `IsScatteredLinearOrder L` holds iff no nontrivial subset of `L` is densely ordered. -/
theorem isScatteredLinearOrder_iff_forall_nontrivial_not_denselyOrdered
    (L : Type*) [LinearOrder L] :
    IsScatteredLinearOrder L ↔ ∀ s : Set L, s.Nontrivial → ¬ DenselyOrdered ↥s :=
  (isScatteredLinearOrder_iff_orderIsScattered L).trans
    (Order.isScattered_iff_forall_nontrivial_not_denselyOrdered)

/-- Four-way equivalence for `IsScatteredLinearOrder L`. -/
theorem isScatteredLinearOrder_tfae (L : Type*) [LinearOrder L] :
    List.TFAE [IsScatteredLinearOrder L, Order.IsScattered L, IsEmpty (ℚ ↪o L),
      ∀ s : Set L, s.Nontrivial → ¬ DenselyOrdered ↥s] := by
  refine List.tfae_of_forall (b := IsScatteredLinearOrder L) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · rfl
  · exact (isScatteredLinearOrder_iff_orderIsScattered L).symm
  · exact (isScatteredLinearOrder_iff L).symm
  · exact (isScatteredLinearOrder_iff_forall_nontrivial_not_denselyOrdered L).symm

private lemma toOrderIsScattered {L : Type*} [LinearOrder L]
    (h : IsScatteredLinearOrder L) : Order.IsScattered L :=
  (isScatteredLinearOrder_iff_orderIsScattered L).mp h

private lemma ofOrderIsScattered {L : Type*} [LinearOrder L]
    (h : Order.IsScattered L) : IsScatteredLinearOrder L :=
  (isScatteredLinearOrder_iff_orderIsScattered L).mpr h

/-- Scattered linear orders pull back along order embeddings across arbitrary universes. -/
theorem IsScatteredLinearOrder.of_orderEmbedding {L₁ : Type*} {L₂ : Type*}
    [LinearOrder L₁] [LinearOrder L₂] (hL₂ : IsScatteredLinearOrder L₂) (f : L₁ ↪o L₂) :
    IsScatteredLinearOrder L₁ :=
  ofOrderIsScattered (Order.IsScattered.of_orderEmbedding (hβ := toOrderIsScattered hL₂) f)

/-- Every subset of a scattered linear order is scattered in its induced order. -/
theorem IsScatteredLinearOrder.subtype {L : Type*} [LinearOrder L]
    (hL : IsScatteredLinearOrder L) (s : Set L) :
    IsScatteredLinearOrder ↥s :=
  hL.of_orderEmbedding (OrderEmbedding.subtype (· ∈ s))

/-- Every subset of a scattered subset is scattered. -/
theorem IsScatteredLinearOrder.subset {L : Type*} [LinearOrder L] {s t : Set L}
    (ht : IsScatteredLinearOrder ↥t) (hst : s ⊆ t) :
    IsScatteredLinearOrder ↥s :=
  ofOrderIsScattered ((toOrderIsScattered ht).subset hst)

/-- Order-isomorphic linear orders are simultaneously scattered. -/
theorem isScatteredLinearOrder_iff_of_orderIso {L₁ : Type*} {L₂ : Type*}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) :
    IsScatteredLinearOrder L₁ ↔ IsScatteredLinearOrder L₂ :=
  ⟨fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding,
    fun h ↦ h.of_orderEmbedding e.toOrderEmbedding⟩

/-- Order-isomorphic linear orders are simultaneously scattered (alias in `OrderIso`). -/
theorem OrderIso.isScatteredLinearOrder_iff {L₁ : Type*} {L₂ : Type*}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) :
    IsScatteredLinearOrder L₁ ↔ IsScatteredLinearOrder L₂ :=
  isScatteredLinearOrder_iff_of_orderIso e

/-- Order reversal preserves `IsScatteredLinearOrder`. -/
theorem IsScatteredLinearOrder.dual {L : Type*} [LinearOrder L]
    (hL : IsScatteredLinearOrder L) : IsScatteredLinearOrder Lᵒᵈ :=
  let _ := toOrderIsScattered hL
  ofOrderIsScattered (Order.instIsScatteredOrderDual)

/-- A linear order `L` is scattered iff its order dual `Lᵒᵈ` is scattered. -/
theorem isScatteredLinearOrder_dual_iff (L : Type*) [LinearOrder L] :
    IsScatteredLinearOrder Lᵒᵈ ↔ IsScatteredLinearOrder L :=
  ⟨fun h ↦ (OrderIso.isScatteredLinearOrder_iff (OrderIso.dualDual L)).mp h.dual,
    IsScatteredLinearOrder.dual⟩

/-- Every well-ordered linear order is scattered. -/
theorem IsScatteredLinearOrder.of_wellFoundedLT (L : Type*) [LinearOrder L] [WellFoundedLT L] :
    IsScatteredLinearOrder L :=
  ofOrderIsScattered Order.instIsScatteredOfWellFoundedLT

/-- Every reverse well-ordered linear order is scattered. -/
theorem IsScatteredLinearOrder.of_wellFoundedGT (L : Type*) [LinearOrder L] [WellFoundedGT L] :
    IsScatteredLinearOrder L :=
  ofOrderIsScattered Order.instIsScatteredOfWellFoundedGT

/-- Every finite linear order is scattered. -/
theorem IsScatteredLinearOrder.of_finite (L : Type*) [LinearOrder L] [Finite L] :
    IsScatteredLinearOrder L :=
  ofOrderIsScattered Order.instIsScatteredOfFinite

/-- Scattered linear orders are closed under indexed lexicographic sums `Σₗ i, L i` over
scattered index chains with scattered fibers. -/
theorem IsScatteredLinearOrder.sigmaLex {I : Type*} {L : I → Type*}
    [LinearOrder I] [∀ i, LinearOrder (L i)]
    (hI : IsScatteredLinearOrder I) (hL : ∀ i, IsScatteredLinearOrder (L i)) :
    IsScatteredLinearOrder (Σₗ i : I, L i) :=
  let _ := toOrderIsScattered hI; let _ := fun i ↦ toOrderIsScattered (hL i)
  ofOrderIsScattered Order.instIsScatteredSigmaLex

/-- Binary lexicographic sums `A ⊕ₗ B` of scattered linear orders are scattered. -/
theorem IsScatteredLinearOrder.sumLex {A : Type*} {B : Type*}
    [LinearOrder A] [LinearOrder B]
    (hA : IsScatteredLinearOrder A) (hB : IsScatteredLinearOrder B) :
    IsScatteredLinearOrder (A ⊕ₗ B) :=
  let _ := toOrderIsScattered hA; let _ := toOrderIsScattered hB
  ofOrderIsScattered Order.instIsScatteredSumLex

/-- Binary lexicographic products `A ×ₗ B` of scattered linear orders are scattered. -/
theorem IsScatteredLinearOrder.prodLex {A : Type*} {B : Type*}
    [LinearOrder A] [LinearOrder B]
    (hA : IsScatteredLinearOrder A) (hB : IsScatteredLinearOrder B) :
    IsScatteredLinearOrder (A ×ₗ B) :=
  (OrderIso.isScatteredLinearOrder_iff (OrderIso.sigmaLexProdLex A B)).mp
    (hA.sigmaLex fun _ ↦ hB)

/-- Binary unions of scattered subsets of a linear order are scattered. -/
theorem IsScatteredLinearOrder.union {L : Type*} [LinearOrder L] {s t : Set L}
    (hs : IsScatteredLinearOrder ↥s) (ht : IsScatteredLinearOrder ↥t) :
    IsScatteredLinearOrder ↥(s ∪ t) :=
  ofOrderIsScattered (Order.isScattered_union (toOrderIsScattered hs) (toOrderIsScattered ht))

/-! ### Section 2: Finite-Interval Condensation and the Condensation Step Operator -/

/-- The finite-interval relation on a linear order `L`: `x` and `y` are related when the
unordered closed interval `Set.uIcc x y` is finite. -/
@[expose]
def FiniteIntervalRel (L : Type u) [LinearOrder L] (x y : L) : Prop := (Set.uIcc x y).Finite

/-- Definitional expansion of `FiniteIntervalRel`. -/
@[grind =]
theorem finiteIntervalRel_def (L : Type u) [LinearOrder L] (x y : L) :
    FiniteIntervalRel L x y = (Set.uIcc x y).Finite := rfl

/-- Characterization of `FiniteIntervalRel` via finiteness of `Set.uIcc`. -/
@[grind =]
theorem finiteIntervalRel_iff {L : Type u} [LinearOrder L] {x y : L} :
    FiniteIntervalRel L x y ↔ (Set.uIcc x y).Finite := Iff.rfl

/-- When `x ≤ y`, `FiniteIntervalRel L x y` holds iff `Set.Icc x y` is finite. -/
theorem finiteIntervalRel_iff_Icc {L : Type u} [LinearOrder L] {x y : L} (hxy : x ≤ y) :
    FiniteIntervalRel L x y ↔ (Set.Icc x y).Finite := by
  rw [finiteIntervalRel_iff, Set.uIcc_of_le hxy]

/-- `FiniteIntervalRel L` is reflexive. -/
@[simp]
theorem finiteIntervalRel_refl (L : Type u) [LinearOrder L] (x : L) :
    FiniteIntervalRel L x x := by
  rw [finiteIntervalRel_iff, Set.uIcc_self]; exact Set.finite_singleton x

/-- `FiniteIntervalRel L` is symmetric. -/
theorem finiteIntervalRel_symm {L : Type u} [LinearOrder L] {x y : L}
    (h : FiniteIntervalRel L x y) : FiniteIntervalRel L y x := by
  rwa [finiteIntervalRel_iff, Set.uIcc_comm]

/-- Symmetry of `FiniteIntervalRel L` as a biconditional. -/
theorem finiteIntervalRel_comm {L : Type u} [LinearOrder L] {x y : L} :
    FiniteIntervalRel L x y ↔ FiniteIntervalRel L y x :=
  ⟨finiteIntervalRel_symm, finiteIntervalRel_symm⟩

/-- `FiniteIntervalRel L` is transitive. -/
theorem finiteIntervalRel_trans {L : Type u} [LinearOrder L] {x y z : L}
    (hxy : FiniteIntervalRel L x y) (hyz : FiniteIntervalRel L y z) :
    FiniteIntervalRel L x z :=
  (hxy.union hyz).subset Set.uIcc_subset_uIcc_union_uIcc

/-- Every equivalence class `{y : L | FiniteIntervalRel L x y}` is order-convex. -/
theorem finiteIntervalRel_ordConnected (L : Type u) [LinearOrder L] (x : L) :
    Set.OrdConnected {y : L | FiniteIntervalRel L x y} := by
  refine ⟨fun a ha b hb z hz ↦ ?_⟩
  have hab := finiteIntervalRel_trans (finiteIntervalRel_symm ha) hb
  exact finiteIntervalRel_trans ha
    (hab.subset (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hz)))

/-- Order isomorphisms preserve and reflect `FiniteIntervalRel`. -/
@[simp, grind =]
theorem finiteIntervalRel_map_iff_of_orderIso {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) {x y : L₁} :
    FiniteIntervalRel L₂ (e x) (e y) ↔ FiniteIntervalRel L₁ x y := by
  rw [finiteIntervalRel_iff, finiteIntervalRel_iff]
  have himg : e '' Set.uIcc x y = Set.uIcc (e x) (e y) := by
    rcases le_total x y with hxy | hyx
    · rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (e.monotone hxy), e.image_Icc]
    · rw [Set.uIcc_of_ge hyx, Set.uIcc_of_ge (e.monotone hyx), e.image_Icc]
  rw [← himg]
  exact ⟨fun h ↦ h.of_finite_image e.injective.injOn, fun h ↦ h.image e⟩

/-- Order reversal preserves and reflects `FiniteIntervalRel`. -/
@[simp, grind =]
theorem finiteIntervalRel_toDual_iff {L : Type u} [LinearOrder L] {x y : L} :
    FiniteIntervalRel Lᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) ↔
      FiniteIntervalRel L x y := by
  rw [finiteIntervalRel_iff, finiteIntervalRel_iff, Set.uIcc_toDual]
  exact ⟨fun h ↦ (h.preimage_embedding OrderDual.ofDual.toEmbedding).subset (fun _ hz ↦ by simpa),
    fun h ↦ h.preimage OrderDual.ofDual.injective.injOn⟩

/-- The finite-block condensation on `L`, collapsing intervals of finite cardinality. -/
@[expose]
def finiteBlockCondensation (L : Type u) [LinearOrder L] : PaperLib.Order.Condensation L where
  r := FiniteIntervalRel L
  iseqv := ⟨finiteIntervalRel_refl L, finiteIntervalRel_symm, finiteIntervalRel_trans⟩
  ordConnected_class' := finiteIntervalRel_ordConnected L

/-- Definitional relation of `finiteBlockCondensation`. -/
theorem finiteBlockCondensation_def (L : Type u) [LinearOrder L] :
    (finiteBlockCondensation L).r = FiniteIntervalRel L := rfl

/-- Characterization of equivalence under `finiteBlockCondensation`. -/
@[simp, grind =]
theorem finiteBlockCondensation_rel_iff {L : Type u} [LinearOrder L] {x y : L} :
    (finiteBlockCondensation L).r x y ↔ FiniteIntervalRel L x y := Iff.rfl

/-- The quotient linear order `L / ~_F` of `L` modulo finite intervals. -/
abbrev FiniteBlockQuotient (L : Type u) [LinearOrder L] : Type u :=
  (finiteBlockCondensation L).Quotient

/-- The discrete equality condensation on `L`, relating only identical elements. -/
@[expose]
def eqCondensation (L : Type u) [LinearOrder L] : PaperLib.Order.Condensation L where
  r := (· = ·)
  iseqv := eq_equivalence
  ordConnected_class' _ := ⟨fun _ ha _ hb _ hz ↦
    le_antisymm (ha.symm ▸ hz.1) (hb.symm ▸ hz.2)⟩

/-- Definitional relation of `eqCondensation`. -/
theorem eqCondensation_def (L : Type u) [LinearOrder L] :
    (eqCondensation L).r = (· = · : L → L → Prop) := rfl

/-- Characterization of equivalence under `eqCondensation`. -/
@[simp, grind =]
theorem eqCondensation_rel_iff {L : Type u} [LinearOrder L] {x y : L} :
    (eqCondensation L).r x y ↔ x = y := Iff.rfl

/-- Canonical order isomorphism identifying `(eqCondensation L).Quotient` with `L`. -/
noncomputable def eqCondensationQuotientOrderIso (L : Type u) [LinearOrder L] :
    (eqCondensation L).Quotient ≃o L :=
  (eqCondensation L).quotientOrderIsoOfSurjective OrderHom.id Function.surjective_id
    fun _ _ ↦ eqCondensation_rel_iff

/-- Evaluation of `eqCondensationQuotientOrderIso` on quotient classes. -/
@[simp, grind =]
theorem eqCondensationQuotientOrderIso_apply {L : Type u} [LinearOrder L] (x : L) :
    eqCondensationQuotientOrderIso L ((eqCondensation L).mk x) = x :=
  (eqCondensation L).quotientOrderIsoOfSurjective_mk OrderHom.id Function.surjective_id
    (fun _ _ ↦ eqCondensation_rel_iff) x

/-- Evaluation of the inverse of `eqCondensationQuotientOrderIso`. -/
@[simp, grind =]
theorem eqCondensationQuotientOrderIso_symm_apply {L : Type u} [LinearOrder L] (x : L) :
    (eqCondensationQuotientOrderIso L).symm x = (eqCondensation L).mk x :=
  (eqCondensationQuotientOrderIso L).symm_apply_eq.mpr (eqCondensationQuotientOrderIso_apply x)

/-- One-step finite-interval condensation operator on `PaperLib.Order.Condensation L`:
`x` and `y` become equivalent in `condenseStep c` iff the closed interval `[c.mk x, c.mk y]`
in the quotient `c.Quotient` is finite. -/
@[expose]
def condenseStep {L : Type u} [LinearOrder L] (c : PaperLib.Order.Condensation L) :
    PaperLib.Order.Condensation L where
  r x y := FiniteIntervalRel c.Quotient (c.mk x) (c.mk y)
  iseqv :=
    ⟨fun x ↦ finiteIntervalRel_refl c.Quotient (c.mk x),
     fun h ↦ finiteIntervalRel_symm h,
     fun h₁ h₂ ↦ finiteIntervalRel_trans h₁ h₂⟩
  ordConnected_class' x := ⟨fun a ha b hb z hz ↦ by
    have haz_q : c.mk z ∈ Set.uIcc (c.mk a) (c.mk b) :=
      Set.Icc_subset_uIcc ⟨c.quotientOrderHom.monotone hz.1, c.quotientOrderHom.monotone hz.2⟩
    have hfin_ab := finiteIntervalRel_trans (finiteIntervalRel_symm ha) hb
    exact finiteIntervalRel_trans ha
      (hfin_ab.subset (Set.uIcc_subset_uIcc Set.left_mem_uIcc haz_q))⟩

/-- Relation characterization of `condenseStep c`. -/
theorem condenseStep_rel_iff {L : Type u} [LinearOrder L] (c : PaperLib.Order.Condensation L)
    {x y : L} :
    (condenseStep c).r x y ↔ (Set.uIcc (c.mk x) (c.mk y)).Finite :=
  Iff.rfl

/-- `condenseStep c` coarsens `c`: every `c`-equivalent pair is `(condenseStep c)`-equivalent. -/
theorem le_condenseStep {L : Type u} [LinearOrder L] (c : PaperLib.Order.Condensation L)
    {x y : L} (h : c.r x y) : (condenseStep c).r x y := by
  rw [condenseStep_rel_iff, c.mk_eq_mk_iff.mpr h, Set.uIcc_self]
  exact Set.finite_singleton _

/-- Applying `condenseStep` to the equality condensation yields `finiteBlockCondensation`. -/
theorem condenseStep_eqCondensation (L : Type u) [LinearOrder L] :
    condenseStep (eqCondensation L) = finiteBlockCondensation L := by
  ext x y
  rw [condenseStep_rel_iff, finiteBlockCondensation_rel_iff]
  have hiso := finiteIntervalRel_map_iff_of_orderIso (eqCondensationQuotientOrderIso L)
    (x := (eqCondensation L).mk x) (y := (eqCondensation L).mk y)
  simpa [eqCondensationQuotientOrderIso_apply, finiteIntervalRel_iff] using hiso.symm

private lemma infinite_uIcc_of_denselyOrdered {α : Type*} [LinearOrder α] [DenselyOrdered α]
    {a b : α} (hab : a < b) : (Set.uIcc a b).Infinite := by
  intro hfin
  rw [Set.uIcc_of_le hab.le] at hfin
  let e : ℕ → ↥(Set.Icc a b) := Nat.rec ⟨a, Set.left_mem_Icc.mpr hab.le⟩ fun _ p ↦
    if hlt : p.1 < b then
      let h := Classical.choose_spec (exists_between hlt)
      ⟨Classical.choose (exists_between hlt), p.2.1.trans h.1.le, h.2.le⟩
    else p
  have he_lt : ∀ n : ℕ, (e n).1 < b := fun n ↦ by
    induction n with
    | zero => exact hab
    | succ n ih =>
      dsimp only [e]; rw [dite_eq_left ih]
      exact (Classical.choose_spec (exists_between ih)).2
  have he_strict : StrictMono e := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [e]; rw [dite_eq_left (he_lt n)]
    exact (Classical.choose_spec (exists_between (he_lt n))).1
  have _ : Infinite ↥(Set.Icc a b) := Infinite.of_injective e he_strict.injective
  exact (Set.finite_coe_iff.mpr hfin).false

/-- Fixed points of `condenseStep` are precisely condensations with densely ordered quotients. -/
theorem condenseStep_eq_self_iff_denselyOrdered {L : Type u} [LinearOrder L]
    (c : PaperLib.Order.Condensation L) :
    condenseStep c = c ↔ DenselyOrdered c.Quotient := by
  constructor
  · intro heq
    refine ⟨c.ind₂ fun x y hlt ↦ ?_⟩
    obtain ⟨_, hnot⟩ := c.mk_lt_mk_iff.mp hlt
    by_contra! hno
    have hsub : Set.uIcc (c.mk x) (c.mk y) ⊆ ({c.mk x, c.mk y} : Set c.Quotient) := fun q hq ↦ by
      rw [Set.uIcc_of_le hlt.le, Set.mem_Icc] at hq
      rcases eq_or_lt_of_le hq.1 with hqx | hxlt
      · exact Or.inl hqx.symm
      · exact Or.inr (le_antisymm hq.2 (hno q hxlt))
    have hrel : (condenseStep c).r x y :=
      (condenseStep_rel_iff c).mpr (((Set.finite_singleton _).insert _).subset hsub)
    rw [heq] at hrel
    exact hnot hrel
  · intro hd
    refine PaperLib.Order.Condensation.ext fun x y ↦ ⟨fun hfin ↦ ?_, le_condenseStep c⟩
    rw [condenseStep_rel_iff] at hfin
    by_contra hnot
    rcases lt_trichotomy (c.mk x) (c.mk y) with hlt | heq | hgt
    · exact infinite_uIcc_of_denselyOrdered hlt hfin
    · exact hnot (c.mk_eq_mk_iff.mp heq)
    · rw [Set.uIcc_comm] at hfin
      exact infinite_uIcc_of_denselyOrdered hgt hfin

/-- `condenseStep` commutes with order duality. -/
theorem condenseStep_dual {L : Type u} [LinearOrder L] (c : PaperLib.Order.Condensation L) :
    (condenseStep c).dual = condenseStep c.dual := by
  ext x y
  rw [PaperLib.Order.Condensation.dual_rel_iff, condenseStep_rel_iff, condenseStep_rel_iff]
  have hiso := finiteIntervalRel_map_iff_of_orderIso c.dualQuotientOrderIso
    (x := OrderDual.toDual (c.mk (OrderDual.ofDual x)))
    (y := OrderDual.toDual (c.mk (OrderDual.ofDual y)))
  rw [c.dualQuotientOrderIso_apply, c.dualQuotientOrderIso_apply, OrderDual.toDual_ofDual,
    OrderDual.toDual_ofDual] at hiso
  rw [← finiteIntervalRel_iff, ← finiteIntervalRel_iff, hiso, finiteIntervalRel_toDual_iff]

/-- Conjugating a condensation along an order isomorphism `e : L₁ ≃o L₂`. -/
@[expose]
def condensationCongr {L₁ : Type u} {L₂ : Type v} [LinearOrder L₁] [LinearOrder L₂]
    (e : L₁ ≃o L₂) (c : PaperLib.Order.Condensation L₁) : PaperLib.Order.Condensation L₂ where
  r y₁ y₂ := c.r (e.symm y₁) (e.symm y₂)
  iseqv := ⟨fun y ↦ c.refl (e.symm y), fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
  ordConnected_class' y := ⟨fun _ ha _ hb _ hz ↦
    (c.ordConnected_classOf (e.symm y)).out ha hb ⟨e.symm.monotone hz.1, e.symm.monotone hz.2⟩⟩

/-- Relation characterization of `condensationCongr`. -/
theorem condensationCongr_rel_iff {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) (c : PaperLib.Order.Condensation L₁)
    {y₁ y₂ : L₂} :
    (condensationCongr e c).r y₁ y₂ ↔ c.r (e.symm y₁) (e.symm y₂) :=
  Iff.rfl

/-- Canonical quotient isomorphism `c.Quotient ≃o (condensationCongr e c).Quotient`. -/
@[expose]
def condensationCongrQuotientOrderIso {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) (c : PaperLib.Order.Condensation L₁) :
    c.Quotient ≃o (condensationCongr e c).Quotient where
  toFun q := _root_.Quotient.liftOn q
    (fun x ↦ (condensationCongr e c).mk (e x)) fun _ _ h ↦ by
      rw [PaperLib.Order.Condensation.mk_eq_mk_iff, condensationCongr_rel_iff, e.symm_apply_apply,
        e.symm_apply_apply]
      exact h
  invFun q := _root_.Quotient.liftOn q
    (fun y ↦ c.mk (e.symm y)) fun _ _ h ↦ c.mk_eq_mk_iff.mpr h
  left_inv q := c.ind (fun x ↦ by
    change c.mk (e.symm (e x)) = c.mk x; rw [e.symm_apply_apply]) q
  right_inv q := (condensationCongr e c).ind (fun y ↦ by
    change (condensationCongr e c).mk (e (e.symm y)) = (condensationCongr e c).mk y
    rw [e.apply_symm_apply]) q
  map_rel_iff' {q₁ q₂} := c.ind₂ (fun x₁ x₂ ↦ by
    change (condensationCongr e c).mk (e x₁) ≤ (condensationCongr e c).mk (e x₂) ↔
      c.mk x₁ ≤ c.mk x₂
    rw [PaperLib.Order.Condensation.mk_le_mk_iff, PaperLib.Order.Condensation.mk_le_mk_iff,
      condensationCongr_rel_iff, e.map_rel_iff, e.symm_apply_apply, e.symm_apply_apply]) q₁ q₂

/-- Evaluation of `condensationCongrQuotientOrderIso`. -/
@[simp, grind =]
theorem condensationCongrQuotientOrderIso_apply {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) (c : PaperLib.Order.Condensation L₁)
    (x : L₁) :
    condensationCongrQuotientOrderIso e c (c.mk x) = (condensationCongr e c).mk (e x) :=
  rfl

/-- `condensationCongr e` maps `eqCondensation L₁` to `eqCondensation L₂`. -/
theorem condensationCongr_eqCondensation {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) :
    condensationCongr e (eqCondensation L₁) = eqCondensation L₂ := by
  ext y₁ y₂
  rw [condensationCongr_rel_iff, eqCondensation_rel_iff, eqCondensation_rel_iff]
  exact e.symm.injective.eq_iff

/-- `condensationCongr e` commutes with `condenseStep`. -/
theorem condensationCongr_condenseStep {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) (c : PaperLib.Order.Condensation L₁) :
    condensationCongr e (condenseStep c) = condenseStep (condensationCongr e c) := by
  ext y₁ y₂
  rw [condensationCongr_rel_iff, condenseStep_rel_iff, condenseStep_rel_iff]
  have hiso := finiteIntervalRel_map_iff_of_orderIso (condensationCongrQuotientOrderIso e c)
    (x := c.mk (e.symm y₁)) (y := c.mk (e.symm y₂))
  rw [condensationCongrQuotientOrderIso_apply, condensationCongrQuotientOrderIso_apply,
    e.apply_symm_apply, e.apply_symm_apply] at hiso
  simpa [finiteIntervalRel_iff] using hiso.symm

/-! ### Section 3: Transfinite Hausdorff Condensation Tower and Hausdorff's Theorem -/

private structure PartialTower (L : Type u) [LinearOrder L] (α : Ordinal.{u}) where
  cond : ∀ β : Ordinal.{u}, β ≤ α → PaperLib.Order.Condensation L
  zero_eq : ∀ h0 : (0 : Ordinal.{u}) ≤ α, cond 0 h0 = eqCondensation L
  succ_eq : ∀ {β : Ordinal.{u}} (hβ : β + 1 ≤ α),
    cond (β + 1) hβ = condenseStep (cond β ((Order.le_succ β).trans hβ))
  limit_eq : ∀ {lam : Ordinal.{u}}, Order.IsSuccLimit lam → ∀ (hlam : lam ≤ α),
    ∀ x y : L, (cond lam hlam).r x y ↔
      ∃ β : Ordinal.{u}, ∃ hβ : β < lam, (cond β (hβ.le.trans hlam)).r x y
  mono : ∀ {β γ : Ordinal.{u}} (hβ : β ≤ α) (hγ : γ ≤ α), β ≤ γ →
    ∀ x y : L, (cond β hβ).r x y → (cond γ hγ).r x y

private lemma ord_le_add_one {a b : Ordinal.{u}} : a ≤ b ↔ a < b + 1 :=
  (Order.succ_eq_add_one b ▸ Order.lt_succ_iff).symm

private noncomputable def partialTowerZero (L : Type u) [LinearOrder L] : PartialTower L 0 where
  cond _ _ := eqCondensation L
  zero_eq _ := rfl
  succ_eq {β} hβ :=
    False.elim (((bot_le : (0 : Ordinal.{u}) ≤ β).trans_lt (Order.lt_succ β)).not_ge hβ)
  limit_eq {_} hlim hlam := False.elim (hlim.pos.not_ge hlam)
  mono _ _ _ _ _ h := h

private noncomputable def partialTowerSucc {L : Type u} [LinearOrder L] (α : Ordinal.{u})
    (T : PartialTower L α) : PartialTower L (α + 1) := by
  classical
  let cond : ∀ β : Ordinal.{u}, β ≤ α + 1 → PaperLib.Order.Condensation L :=
    fun β _ ↦ if hle : β ≤ α then T.cond β hle else condenseStep (T.cond α le_rfl)
  have hle_eq : ∀ {β : Ordinal.{u}} (hle : β ≤ α) (hβ : β ≤ α + 1), cond β hβ = T.cond β hle :=
    fun hle _ ↦ dite_eq_left hle
  have htop_eq : ∀ htop : α + 1 ≤ α + 1, cond (α + 1) htop = condenseStep (T.cond α le_rfl) :=
    fun _ ↦ dite_eq_right (Order.lt_succ α).not_ge
  refine
    { cond := cond
      zero_eq := fun h0 ↦ by
        change cond ⊥ h0 = eqCondensation L
        rw [hle_eq (bot_le : (⊥ : Ordinal.{u}) ≤ α) h0]; exact T.zero_eq bot_le
      succ_eq := fun {β} hβ ↦ by
        by_cases hβα : β + 1 ≤ α
        · rw [hle_eq hβα hβ, hle_eq ((Order.le_succ β).trans hβα) ((Order.le_succ β).trans hβ)]
          exact T.succ_eq hβα
        · have hβ_eq : β = α := le_antisymm (ord_le_add_one.mpr ((Order.lt_succ β).trans_le hβ))
            (ord_le_add_one.mpr (lt_of_not_ge hβα))
          subst hβ_eq; rw [htop_eq hβ, hle_eq le_rfl ((Order.le_succ β).trans hβ)]
      limit_eq := fun {lam} hlim hlam x y ↦ by
        have hlt : lam < α + 1 := lt_of_le_of_ne hlam fun heq ↦ by
          rw [heq] at hlim; exact Order.not_isSuccLimit_succ α hlim
        have hlam_le : lam ≤ α := ord_le_add_one.mpr hlt
        rw [hle_eq hlam_le hlam, T.limit_eq hlim hlam_le]
        exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, by rwa [hle_eq (hβ.le.trans hlam_le) (hβ.le.trans hlam)]⟩,
          fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, by rwa [← hle_eq (hβ.le.trans hlam_le) (hβ.le.trans hlam)]⟩⟩
      mono := fun {β γ} hβ hγ hβγ x y hrel ↦ by
        by_cases hγα : γ ≤ α
        · rw [hle_eq (hβγ.trans hγα) hβ] at hrel; rw [hle_eq hγα hγ]
          exact T.mono (hβγ.trans hγα) hγα hβγ x y hrel
        · have hγ_eq : γ = α + 1 := le_antisymm hγ (Order.add_one_le_iff.mpr (lt_of_not_ge hγα))
          subst hγ_eq; rw [htop_eq hγ]
          by_cases hβα : β ≤ α
          · rw [hle_eq hβα hβ] at hrel
            exact le_condenseStep (T.cond α le_rfl) (T.mono hβα le_rfl hβα x y hrel)
          · have hβ_eq : β = α + 1 :=
              le_antisymm hβ (Order.add_one_le_iff.mpr (lt_of_not_ge hβα))
            subst hβ_eq; rwa [htop_eq hβ] at hrel }

private lemma partialTower_agrees {L : Type u} [LinearOrder L] {α₁ α₂ : Ordinal.{u}}
    (T₁ : PartialTower L α₁) (T₂ : PartialTower L α₂) :
    ∀ γ : Ordinal.{u}, ∀ (h₁ : γ ≤ α₁) (h₂ : γ ≤ α₂), T₁.cond γ h₁ = T₂.cond γ h₂ := by
  intro γ
  refine Ordinal.limitRecOn γ (fun h₁ h₂ ↦ (T₁.zero_eq h₁).trans (T₂.zero_eq h₂).symm)
    (fun β ih h₁ h₂ ↦ by
      have hβ₁ := (Order.le_succ β).trans h₁; have hβ₂ := (Order.le_succ β).trans h₂
      rw [T₁.succ_eq h₁, T₂.succ_eq h₂, ih hβ₁ hβ₂])
    (fun lam hlim ih h₁ h₂ ↦ PaperLib.Order.Condensation.ext fun x y ↦ by
      rw [T₁.limit_eq hlim h₁, T₂.limit_eq hlim h₂]
      exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, by rwa [← ih β hβ (hβ.le.trans h₁) (hβ.le.trans h₂)]⟩,
        fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, by rwa [ih β hβ (hβ.le.trans h₁) (hβ.le.trans h₂)]⟩⟩)

private noncomputable def partialTowerLimit {L : Type u} [LinearOrder L] (lam : Ordinal.{u})
    (hlim : Order.IsSuccLimit lam) (prev : ∀ β < lam, PartialTower L β) :
    PartialTower L lam := by
  classical
  let limCond : PaperLib.Order.Condensation L :=
    { r := fun x y ↦ ∃ β : Ordinal.{u}, ∃ hβ : β < lam, ((prev β hβ).cond β le_rfl).r x y
      iseqv :=
        ⟨fun x ↦ ⟨0, hlim.pos, ((prev 0 hlim.pos).cond 0 le_rfl).refl x⟩,
         fun ⟨β, hβ, hxy⟩ ↦ ⟨β, hβ, ((prev β hβ).cond β le_rfl).symm hxy⟩,
         fun ⟨β₁, hβ₁, hxy⟩ ⟨β₂, hβ₂, hyz⟩ ↦ by
           let γ := max β₁ β₂
           have hγ : γ < lam := max_lt hβ₁ hβ₂
           have heq₁ := partialTower_agrees (prev β₁ hβ₁) (prev γ hγ) β₁ le_rfl (le_max_left _ _)
           have heq₂ := partialTower_agrees (prev β₂ hβ₂) (prev γ hγ) β₂ le_rfl (le_max_right _ _)
           have h₁ := (prev γ hγ).mono (le_max_left _ _) le_rfl (le_max_left _ _) _ _ (heq₁ ▸ hxy)
           have h₂ := (prev γ hγ).mono (le_max_right _ _) le_rfl (le_max_right _ _) _ _ (heq₂ ▸ hyz)
           exact ⟨γ, hγ, ((prev γ hγ).cond γ le_rfl).trans h₁ h₂⟩⟩
      ordConnected_class' := fun x ↦ ⟨fun a ⟨β₁, hβ₁, ha⟩ b ⟨β₂, hβ₂, hb⟩ z hz ↦ by
        let γ := max β₁ β₂
        have hγ : γ < lam := max_lt hβ₁ hβ₂
        have heq₁ := partialTower_agrees (prev β₁ hβ₁) (prev γ hγ) β₁ le_rfl (le_max_left _ _)
        have heq₂ := partialTower_agrees (prev β₂ hβ₂) (prev γ hγ) β₂ le_rfl (le_max_right _ _)
        have ha' := (prev γ hγ).mono (le_max_left _ _) le_rfl (le_max_left _ _) _ _ (heq₁ ▸ ha)
        have hb' := (prev γ hγ).mono (le_max_right _ _) le_rfl (le_max_right _ _) _ _ (heq₂ ▸ hb)
        exact ⟨γ, hγ, (((prev γ hγ).cond γ le_rfl).ordConnected_classOf x).out ha' hb' hz⟩⟩ }
  let cond : ∀ β : Ordinal.{u}, β ≤ lam → PaperLib.Order.Condensation L :=
    fun β _ ↦ if hlt : β < lam then (prev β hlt).cond β le_rfl else limCond
  have hlt_eq : ∀ {β : Ordinal.{u}} (hlt : β < lam) (hβ : β ≤ lam),
      cond β hβ = (prev β hlt).cond β le_rfl := fun hlt _ ↦ dite_eq_left hlt
  have htop_eq : ∀ htop : lam ≤ lam, cond lam htop = limCond :=
    fun _ ↦ dite_eq_right (lt_irrefl lam)
  have hprev : ∀ {γ β : Ordinal.{u}} (hγ : γ < lam) (hle : β ≤ γ) (hβ : β ≤ lam),
      cond β hβ = (prev γ hγ).cond β hle := fun {γ β} hγ hle hβ ↦ by
    rw [hlt_eq (hle.trans_lt hγ) hβ]
    exact partialTower_agrees (prev β (hle.trans_lt hγ)) (prev γ hγ) β le_rfl hle
  refine
    { cond := cond
      zero_eq := fun h0 ↦ by rw [hlt_eq hlim.pos h0]; exact (prev 0 hlim.pos).zero_eq le_rfl
      succ_eq := fun {β} hβ ↦ by
        have hβ1_lt : β + 1 < lam := lt_of_le_of_ne hβ fun heq ↦ by
          rw [← heq] at hlim; exact Order.not_isSuccLimit_succ β hlim
        rw [hlt_eq hβ1_lt hβ, hprev hβ1_lt (Order.le_succ β) ((Order.le_succ β).trans hβ)]
        exact (prev (β + 1) hβ1_lt).succ_eq le_rfl
      limit_eq := fun {μ} hμlim hμ x y ↦ by
        rcases eq_or_lt_of_le hμ with rfl | hμlt
        · rw [htop_eq hμ]
          exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, by rwa [hlt_eq hβ hβ.le]⟩,
            fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, by rwa [← hlt_eq hβ hβ.le]⟩⟩
        · rw [hlt_eq hμlt hμ, (prev μ hμlt).limit_eq hμlim le_rfl]
          exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, by rwa [hprev hμlt hβ.le (hβ.le.trans hμ)]⟩,
            fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, by rwa [← hprev hμlt hβ.le (hβ.le.trans hμ)]⟩⟩
      mono := fun {β γ} hβ hγ hβγ x y hrel ↦ by
        rcases eq_or_lt_of_le hγ with rfl | hγlt
        · rw [htop_eq hγ]
          rcases eq_or_lt_of_le hβ with rfl | hβlt
          · rwa [htop_eq hβ] at hrel
          · refine ⟨β, hβlt, ?_⟩; rwa [← hlt_eq hβlt hβ]
        · have hβlt : β < lam := hβγ.trans_lt hγlt
          rw [hprev hγlt hβγ hβ] at hrel; rw [hlt_eq hγlt hγ]
          exact (prev γ hγlt).mono hβγ le_rfl hβγ x y hrel }

private noncomputable def partialTower (L : Type u) [LinearOrder L] (α : Ordinal.{u}) :
    PartialTower L α :=
  Ordinal.limitRecOn α (partialTowerZero L) partialTowerSucc partialTowerLimit

/-- The transfinite Hausdorff condensation tower `c_α` on a linear order `L`, defined by
transfinite recursion on `α : Ordinal.{u}` starting from `eqCondensation L` at `0`,
applying `condenseStep` at successor stages `α + 1`, and taking the union of equivalence
relations at limit ordinals. -/
noncomputable def hausdorffTowerCondensation (L : Type u) [LinearOrder L] (α : Ordinal.{u}) :
    PaperLib.Order.Condensation L :=
  (partialTower L α).cond α le_rfl

/-- At stage `0`, `hausdorffTowerCondensation L 0` is the discrete equality condensation. -/
@[simp]
theorem hausdorffTowerCondensation_zero (L : Type u) [LinearOrder L] :
    hausdorffTowerCondensation L 0 = eqCondensation L :=
  (partialTower L 0).zero_eq le_rfl

/-- At successor stage `α + 1`, `hausdorffTowerCondensation L (α + 1)` applies `condenseStep`
to `hausdorffTowerCondensation L α`. -/
@[simp]
theorem hausdorffTowerCondensation_succ (L : Type u) [LinearOrder L] (α : Ordinal.{u}) :
    hausdorffTowerCondensation L (α + 1) = condenseStep (hausdorffTowerCondensation L α) := by
  have h1 : hausdorffTowerCondensation L (α + 1) =
      condenseStep ((partialTower L (α + 1)).cond α (Order.le_succ α)) :=
    (partialTower L (α + 1)).succ_eq le_rfl
  have h2 := partialTower_agrees (partialTower L (α + 1)) (partialTower L α) α
    (Order.le_succ α) le_rfl
  rw [h1, h2]; rfl

/-- At stage `1`, `hausdorffTowerCondensation L 1` is `finiteBlockCondensation L`. -/
@[simp]
theorem hausdorffTowerCondensation_one (L : Type u) [LinearOrder L] :
    hausdorffTowerCondensation L 1 = finiteBlockCondensation L := by
  rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm,
    hausdorffTowerCondensation_succ, hausdorffTowerCondensation_zero, condenseStep_eqCondensation]

/-- At any limit ordinal `lam`, two elements are related in `hausdorffTowerCondensation L lam`
iff they are related at some strictly smaller stage `β < lam`. -/
theorem hausdorffTowerCondensation_limit (L : Type u) [LinearOrder L] {lam : Ordinal.{u}}
    (hlim : Order.IsSuccLimit lam) {x y : L} :
    (hausdorffTowerCondensation L lam).r x y ↔
      ∃ β : Ordinal.{u}, β < lam ∧ (hausdorffTowerCondensation L β).r x y := by
  have hlim_eq := (partialTower L lam).limit_eq hlim le_rfl x y
  change (hausdorffTowerCondensation L lam).r x y ↔
    ∃ β : Ordinal.{u}, ∃ hβ : β < lam, ((partialTower L lam).cond β hβ.le).r x y at hlim_eq
  rw [hlim_eq]
  refine ⟨fun ⟨β, hβ, hrel⟩ ↦ ⟨β, hβ, ?_⟩, fun ⟨β, hβ, hrel⟩ ↦ ⟨β, hβ, ?_⟩⟩
  · have hag := partialTower_agrees (partialTower L lam) (partialTower L β) β hβ.le le_rfl
    change (hausdorffTowerCondensation L β).r x y; unfold hausdorffTowerCondensation
    rwa [← hag]
  · have hag := partialTower_agrees (partialTower L lam) (partialTower L β) β hβ.le le_rfl
    rwa [hag]

/-- Monotonicity of the Hausdorff condensation tower: for `β ≤ α`, `c_α` coarsens `c_β`. -/
theorem hausdorffTowerCondensation_mono (L : Type u) [LinearOrder L] {β α : Ordinal.{u}}
    (hβα : β ≤ α) {x y : L} (hrel : (hausdorffTowerCondensation L β).r x y) :
    (hausdorffTowerCondensation L α).r x y := by
  have hag := partialTower_agrees (partialTower L α) (partialTower L β) β hβα le_rfl
  exact (partialTower L α).mono hβα le_rfl hβα x y (hag ▸ hrel)

/-- Relation characterization at `0`: `(hausdorffTowerCondensation L 0).r x y ↔ x = y`. -/
@[simp]
theorem hausdorffTowerCondensation_zero_rel_iff {L : Type u} [LinearOrder L] {x y : L} :
    (hausdorffTowerCondensation L 0).r x y ↔ x = y := by
  rw [hausdorffTowerCondensation_zero, eqCondensation_rel_iff]

/-- Relation characterization at `1`:
`(hausdorffTowerCondensation L 1).r x y ↔ FiniteIntervalRel L x y`. -/
@[simp]
theorem hausdorffTowerCondensation_one_rel_iff {L : Type u} [LinearOrder L] {x y : L} :
    (hausdorffTowerCondensation L 1).r x y ↔ FiniteIntervalRel L x y := by
  rw [hausdorffTowerCondensation_one, finiteBlockCondensation_rel_iff]

/-- Quotient isomorphism at stage `0`: `(hausdorffTowerCondensation L 0).Quotient ≃o L`. -/
noncomputable def hausdorffTowerCondensationZeroOrderIso (L : Type u) [LinearOrder L] :
    (hausdorffTowerCondensation L 0).Quotient ≃o L :=
  (hausdorffTowerCondensation L 0).quotientOrderIsoOfSurjective OrderHom.id Function.surjective_id
    fun _ _ ↦ hausdorffTowerCondensation_zero_rel_iff

/-- Evaluation of `hausdorffTowerCondensationZeroOrderIso` on quotient classes. -/
@[simp, grind =]
theorem hausdorffTowerCondensationZeroOrderIso_apply {L : Type u} [LinearOrder L] (x : L) :
    hausdorffTowerCondensationZeroOrderIso L ((hausdorffTowerCondensation L 0).mk x) = x :=
  (hausdorffTowerCondensation L 0).quotientOrderIsoOfSurjective_mk OrderHom.id
    Function.surjective_id (fun _ _ ↦ hausdorffTowerCondensation_zero_rel_iff) x

/-- Duality commutes with the Hausdorff condensation tower. -/
theorem hausdorffTowerCondensation_dual (L : Type u) [LinearOrder L] (α : Ordinal.{u}) :
    (hausdorffTowerCondensation L α).dual = hausdorffTowerCondensation Lᵒᵈ α := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · ext x y
    rw [PaperLib.Order.Condensation.dual_rel_iff, hausdorffTowerCondensation_zero_rel_iff,
      hausdorffTowerCondensation_zero_rel_iff]
    exact OrderDual.ofDual_inj
  · intro β ih
    rw [hausdorffTowerCondensation_succ, hausdorffTowerCondensation_succ, condenseStep_dual, ih]
  · intro lam hlim ih
    ext x y
    rw [PaperLib.Order.Condensation.dual_rel_iff,
      hausdorffTowerCondensation_limit L hlim, hausdorffTowerCondensation_limit Lᵒᵈ hlim]
    exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, by rwa [← ih β hβ]⟩,
      fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, by rwa [← ih β hβ] at h⟩⟩

/-- Isomorphism invariance of the Hausdorff condensation tower across arbitrary universes. -/
theorem hausdorffTowerCondensation_congr {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) (α : Ordinal.{0}) :
    condensationCongr e (hausdorffTowerCondensation L₁ (Ordinal.lift.{u} α)) =
      hausdorffTowerCondensation L₂ (Ordinal.lift.{v} α) := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · rw [Ordinal.lift_zero, Ordinal.lift_zero, hausdorffTowerCondensation_zero,
      hausdorffTowerCondensation_zero, condensationCongr_eqCondensation]
  · intro β ih
    rw [Ordinal.lift_add_one, Ordinal.lift_add_one, hausdorffTowerCondensation_succ,
      hausdorffTowerCondensation_succ, condensationCongr_condenseStep, ih]
  · intro lam hlim ih
    ext y₁ y₂
    have hlim_u := Ordinal.isSuccLimit_lift.mpr hlim
    have hlim_v := Ordinal.isSuccLimit_lift.mpr hlim
    rw [condensationCongr_rel_iff, hausdorffTowerCondensation_limit L₁ hlim_u,
      hausdorffTowerCondensation_limit L₂ hlim_v]
    refine ⟨fun ⟨γ, hγ, h⟩ ↦ ?_, fun ⟨γ, hγ, h⟩ ↦ ?_⟩
    · obtain ⟨β, hβ, rfl⟩ := Ordinal.lt_lift_iff.mp hγ
      exact ⟨Ordinal.lift.{v} β, Ordinal.lift_lt.mpr hβ, by rwa [← ih β hβ]⟩
    · obtain ⟨β, hβ, rfl⟩ := Ordinal.lt_lift_iff.mp hγ
      exact ⟨Ordinal.lift.{u} β, Ordinal.lift_lt.mpr hβ, by rwa [← ih β hβ] at h⟩

/-- Same-universe isomorphism invariance of the Hausdorff condensation tower. -/
theorem OrderIso.hausdorffTowerCondensation_congr {L₁ : Type u} {L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) (α : Ordinal.{u}) :
    condensationCongr e (hausdorffTowerCondensation L₁ α) = hausdorffTowerCondensation L₂ α := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · rw [hausdorffTowerCondensation_zero, hausdorffTowerCondensation_zero,
      condensationCongr_eqCondensation]
  · intro β ih
    rw [hausdorffTowerCondensation_succ, hausdorffTowerCondensation_succ,
      condensationCongr_condenseStep, ih]
  · intro lam hlim ih
    ext y₁ y₂
    rw [condensationCongr_rel_iff,
      hausdorffTowerCondensation_limit L₁ hlim, hausdorffTowerCondensation_limit L₂ hlim]
    exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, by rwa [← ih β hβ]⟩,
      fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, by rwa [← ih β hβ] at h⟩⟩

private lemma isScatteredLinearOrder_of_condenseStep_fibers {L : Type u} [LinearOrder L]
    (c : PaperLib.Order.Condensation L) (hc : ∀ z : L, IsScatteredLinearOrder ↥(c.classOf z))
    {x y : L} (hrel : (condenseStep c).r x y) :
    IsScatteredLinearOrder ↥(Set.uIcc x y) := by
  rw [condenseStep_rel_iff] at hrel
  let Q₀ := ↥(Set.uIcc (c.mk x) (c.mk y))
  have _ : Finite Q₀ := hrel.to_subtype
  let φ : ↥(Set.uIcc x y) →o Q₀ :=
    ⟨fun z ↦ ⟨c.mk z.1, c.quotientOrderHom.monotone.mapsTo_uIcc z.2⟩,
      fun _ _ h ↦ c.quotientOrderHom.monotone h⟩
  have hfib_sc : ∀ q : Q₀, IsScatteredLinearOrder (φ.fiber q) := fun q ↦ by
    obtain ⟨w, hw⟩ := c.surjective_mk q.1
    let emb : φ.fiber q ↪o ↥(c.classOf w) :=
      OrderEmbedding.ofStrictMono
        (fun z ↦ ⟨z.1.1, by
          rw [c.mem_classOf_iff, ← c.mk_eq_mk_iff, hw]
          exact (congrArg Subtype.val z.2).symm⟩)
        fun _ _ h ↦ h
    exact (hc w).of_orderEmbedding emb
  exact (OrderIso.isScatteredLinearOrder_iff φ.fiberSigmaOrderIso).mpr
    ((IsScatteredLinearOrder.of_finite Q₀).sigmaLex hfib_sc)

private noncomputable def ratOrderIsoIoo : ℚ ≃o ↥(Set.Ioo (0 : ℚ) 1) :=
  let _ : Nonempty ↥(Set.Ioo (0 : ℚ) 1) := ⟨⟨1 / 2, one_half_pos, one_half_lt_one⟩⟩
  let _ : DenselyOrdered ↥(Set.Ioo (0 : ℚ) 1) :=
    ⟨fun p q hpq ↦ let ⟨m, hpm, hmq⟩ := exists_between (Subtype.coe_lt_coe.mpr hpq)
      ⟨⟨m, p.2.1.trans hpm, hmq.trans q.2.2⟩, hpm, hmq⟩⟩
  let _ : NoMinOrder ↥(Set.Ioo (0 : ℚ) 1) :=
    ⟨fun p ↦ let ⟨m, h0m, hmp⟩ := exists_between p.2.1
      ⟨⟨m, h0m, hmp.trans p.2.2⟩, hmp⟩⟩
  let _ : NoMaxOrder ↥(Set.Ioo (0 : ℚ) 1) :=
    ⟨fun p ↦ let ⟨m, hpm, hm1⟩ := exists_between p.2.2
      ⟨⟨m, p.2.1.trans hpm, hm1⟩, hpm⟩⟩
  Classical.choice (Order.iso_of_countable_dense (α := ℚ) (β := ↥(Set.Ioo (0 : ℚ) 1)))

private lemma isScatteredLinearOrder_classOf_of_uIcc {L : Type u} [LinearOrder L]
    (c : PaperLib.Order.Condensation L)
    (h_uIcc : ∀ x y : L, c.r x y → IsScatteredLinearOrder ↥(Set.uIcc x y))
    (z : L) : IsScatteredLinearOrder ↥(c.classOf z) := by
  rw [isScatteredLinearOrder_iff]
  refine ⟨fun φ ↦ ?_⟩
  let a : L := (φ 0).1
  let b : L := (φ 1).1
  have hab_rel : c.r a b := c.trans (c.symm (φ 0).2) (φ 1).2
  have hab_lt : a < b := Subtype.coe_lt_coe.mpr (φ.strictMono zero_lt_one)
  let ψ : ↥(Set.Ioo (0 : ℚ) 1) ↪o ↥(Set.uIcc a b) :=
    OrderEmbedding.ofStrictMono
      (fun q ↦ ⟨(φ q.1).1, by
        rw [Set.uIcc_of_le hab_lt.le, Set.mem_Icc]
        exact ⟨(Subtype.coe_lt_coe.mpr (φ.strictMono q.2.1)).le,
          (Subtype.coe_lt_coe.mpr (φ.strictMono q.2.2)).le⟩⟩)
      fun _ _ hlt ↦ Subtype.coe_lt_coe.mp (φ.strictMono (Subtype.coe_lt_coe.mpr hlt))
  exact (isScatteredLinearOrder_iff _).mp (h_uIcc a b hab_rel) |>.false
    (ratOrderIsoIoo.toOrderEmbedding.trans ψ)

private lemma isScatteredLinearOrder_uIcc_and_classOf_tower {L : Type u} [LinearOrder L]
    (α : Ordinal.{u}) :
    (∀ x y : L, (hausdorffTowerCondensation L α).r x y →
      IsScatteredLinearOrder ↥(Set.uIcc x y)) ∧
    (∀ z : L, IsScatteredLinearOrder ↥((hausdorffTowerCondensation L α).classOf z)) := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · have h_uIcc : ∀ x y : L, (hausdorffTowerCondensation L 0).r x y →
        IsScatteredLinearOrder ↥(Set.uIcc x y) := by
      intro x y hrel
      rw [hausdorffTowerCondensation_zero_rel_iff] at hrel
      subst hrel; rw [Set.uIcc_self]; exact IsScatteredLinearOrder.of_finite _
    exact ⟨h_uIcc, isScatteredLinearOrder_classOf_of_uIcc _ h_uIcc⟩
  · intro β ih
    have h_uIcc : ∀ x y : L, (hausdorffTowerCondensation L (β + 1)).r x y →
        IsScatteredLinearOrder ↥(Set.uIcc x y) := fun x y hrel ↦ by
      rw [hausdorffTowerCondensation_succ] at hrel
      exact isScatteredLinearOrder_of_condenseStep_fibers
        (hausdorffTowerCondensation L β) ih.2 hrel
    exact ⟨h_uIcc, isScatteredLinearOrder_classOf_of_uIcc _ h_uIcc⟩
  · intro lam hlim ih
    have h_uIcc : ∀ x y : L, (hausdorffTowerCondensation L lam).r x y →
        IsScatteredLinearOrder ↥(Set.uIcc x y) := fun x y hrel ↦ by
      obtain ⟨β, hβ, hβ_rel⟩ := (hausdorffTowerCondensation_limit L hlim).mp hrel
      exact (ih β hβ).1 x y hβ_rel
    exact ⟨h_uIcc, isScatteredLinearOrder_classOf_of_uIcc _ h_uIcc⟩

/-- Every closed interval `[x, y]` whose endpoints are equivalent at stage `α` is scattered. -/
theorem isScatteredLinearOrder_uIcc_of_hausdorffTowerRel {L : Type u} [LinearOrder L]
    {α : Ordinal.{u}} {x y : L} (hrel : (hausdorffTowerCondensation L α).r x y) :
    IsScatteredLinearOrder ↥(Set.uIcc x y) :=
  (isScatteredLinearOrder_uIcc_and_classOf_tower α).1 x y hrel

/-- Every equivalence class of `hausdorffTowerCondensation L α` is a scattered suborder. -/
theorem isScatteredLinearOrder_classOf_hausdorffTower {L : Type u} [LinearOrder L]
    (α : Ordinal.{u}) (z : L) :
    IsScatteredLinearOrder ↥((hausdorffTowerCondensation L α).classOf z) :=
  (isScatteredLinearOrder_uIcc_and_classOf_tower α).2 z

/-- If the `α`-th Hausdorff condensation quotient collapses to a `Subsingleton`, then `L` is
scattered. -/
theorem isScatteredLinearOrder_of_subsingleton_hausdorffTowerQuotient {L : Type u}
    [LinearOrder L] {α : Ordinal.{u}}
    (hsub : Subsingleton (hausdorffTowerCondensation L α).Quotient) :
    IsScatteredLinearOrder L := by
  by_cases hne : Nonempty L
  · obtain ⟨z⟩ := hne
    have hall := (hausdorffTowerCondensation L α).subsingleton_quotient_iff.mp hsub z
    let emb : L ↪o ↥((hausdorffTowerCondensation L α).classOf z) :=
      OrderEmbedding.ofStrictMono
        (fun y ↦ ⟨y, (hausdorffTowerCondensation L α).mem_classOf_iff.mpr (hall y)⟩)
        fun _ _ h ↦ h
    exact (isScatteredLinearOrder_classOf_hausdorffTower α z).of_orderEmbedding emb
  · have : IsEmpty L := not_nonempty_iff.mp hne
    exact IsScatteredLinearOrder.of_finite L

/-- Stabilization of the Hausdorff condensation tower: there exists an ordinal
`α < (Order.succ #(L × L)).ord` at which
`hausdorffTowerCondensation L (α + 1) = hausdorffTowerCondensation L α`. -/
theorem exists_hausdorffTowerCondensation_fixedPoint (L : Type u) [LinearOrder L] :
    ∃ α : Ordinal.{u}, α < (Order.succ #(L × L)).ord ∧
      hausdorffTowerCondensation L (α + 1) = hausdorffTowerCondensation L α := by
  let θ : Ordinal.{u} := (Order.succ #(L × L)).ord
  by_contra! hno
  have hstrict : ∀ α < θ,
      ∃ p : L × L, (hausdorffTowerCondensation L (α + 1)).r p.1 p.2 ∧
        ¬ (hausdorffTowerCondensation L α).r p.1 p.2 := fun α hα ↦ by
    by_contra! hsub
    exact hno α hα (PaperLib.Order.Condensation.ext fun x y ↦
      ⟨fun h ↦ hsub (x, y) h, hausdorffTowerCondensation_mono L (Order.le_succ α)⟩)
  let f : θ.ToType → L × L := fun b ↦
    Classical.choose (hstrict (Ordinal.typein (α := θ.ToType) (· < ·) b)
      (Ordinal.typein_lt_self b))
  have hf_inj : Function.Injective f := fun b₁ b₂ heq ↦ by
    by_contra hne
    have hlt_or_gt : b₁ < b₂ ∨ b₂ < b₁ := lt_or_gt_of_ne hne
    have hstep : ∀ {u₁ u₂ : θ.ToType}, u₁ < u₂ → f u₁ = f u₂ → False := by
      intro u₁ u₂ hu hequ
      let α₁ := Ordinal.typein (α := θ.ToType) (· < ·) u₁
      let α₂ := Ordinal.typein (α := θ.ToType) (· < ·) u₂
      have hs₁ := Classical.choose_spec (hstrict α₁ (Ordinal.typein_lt_self u₁))
      have hs₂ := Classical.choose_spec (hstrict α₂ (Ordinal.typein_lt_self u₂))
      have hα₁₂ : α₁ + 1 ≤ α₂ :=
        Order.add_one_le_iff.mpr ((Ordinal.typein_lt_typein (· < ·)).mpr hu)
      have hrel₂ : (hausdorffTowerCondensation L α₂).r (f u₁).1 (f u₁).2 :=
        hausdorffTowerCondensation_mono L hα₁₂ hs₁.1
      rw [hequ] at hrel₂
      exact hs₂.2 hrel₂
    exact hlt_or_gt.elim (fun h ↦ hstep h heq) (fun h ↦ hstep h heq.symm)
  have hcard_lt : #(L × L) < #θ.ToType := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact Order.lt_succ #(L × L)
  exact hcard_lt.not_ge (Cardinal.mk_le_of_injective hf_inj)

/-- Existence of a stabilization stage in the Hausdorff condensation tower. -/
theorem exists_hausdorffTowerCondensation_fixedPoint_exists (L : Type u) [LinearOrder L] :
    ∃ α : Ordinal.{u}, hausdorffTowerCondensation L (α + 1) = hausdorffTowerCondensation L α :=
  let ⟨α, _, h⟩ := exists_hausdorffTowerCondensation_fixedPoint L
  ⟨α, h⟩

/-- Any nontrivial fixed point of `condenseStep` has a densely ordered quotient, receives an
order embedding of `ℚ` into the quotient via Cantor's theorem, and embeds `ℚ` into `L`. -/
theorem nonempty_rat_orderEmbedding_of_fixedPoint_nontrivial {L : Type u} [LinearOrder L]
    (c : PaperLib.Order.Condensation L) (hfix : condenseStep c = c) (hne : Nontrivial c.Quotient) :
    DenselyOrdered c.Quotient ∧ Nonempty (ℚ ↪o c.Quotient) ∧ Nonempty (ℚ ↪o L) := by
  have hd : DenselyOrdered c.Quotient := (condenseStep_eq_self_iff_denselyOrdered c).mp hfix
  obtain ⟨emb_q⟩ := Order.embedding_from_countable_to_dense ℚ c.Quotient
  exact ⟨hd, ⟨emb_q⟩, ⟨emb_q.trans c.outEmbedding⟩⟩

/-- Every condensation fixed point with nontrivial quotient implies `¬ IsScatteredLinearOrder L`. -/
theorem not_isScatteredLinearOrder_of_fixedPoint_nontrivial {L : Type u} [LinearOrder L]
    (c : PaperLib.Order.Condensation L) (hfix : condenseStep c = c) (hne : Nontrivial c.Quotient) :
    ¬ IsScatteredLinearOrder L := by
  obtain ⟨_, _, ⟨emb⟩⟩ := nonempty_rat_orderEmbedding_of_fixedPoint_nontrivial c hfix hne
  exact fun hsc ↦ hsc.false emb

/-- The Hausdorff condensation rank of a linear order `L`: the least ordinal `α` where
`hausdorffTowerCondensation L (α + 1) = hausdorffTowerCondensation L α`. -/
@[expose]
noncomputable def hausdorffCondensationRank (L : Type u) [LinearOrder L] : Ordinal.{u} :=
  sInf {α : Ordinal.{u} |
    hausdorffTowerCondensation L (α + 1) = hausdorffTowerCondensation L α}

/-- Definitional expansion of `hausdorffCondensationRank`. -/
theorem hausdorffCondensationRank_def (L : Type u) [LinearOrder L] :
    hausdorffCondensationRank L =
      sInf {α : Ordinal.{u} |
        hausdorffTowerCondensation L (α + 1) = hausdorffTowerCondensation L α} :=
  rfl

/-- `hausdorffCondensationRank L` is a fixed point of `condenseStep` in the Hausdorff tower. -/
theorem hausdorffCondensationRank_fixedPoint (L : Type u) [LinearOrder L] :
    hausdorffTowerCondensation L (hausdorffCondensationRank L + 1) =
      hausdorffTowerCondensation L (hausdorffCondensationRank L) :=
  csInf_mem (show {α : Ordinal.{u} |
    hausdorffTowerCondensation L (α + 1) = hausdorffTowerCondensation L α}.Nonempty from
    exists_hausdorffTowerCondensation_fixedPoint_exists L)

/-- Minimality of `hausdorffCondensationRank L`: any stage `α` where `c_{α+1} = c_α` satisfies
`hausdorffCondensationRank L ≤ α`. -/
theorem hausdorffCondensationRank_le {L : Type u} [LinearOrder L] {α : Ordinal.{u}}
    (h : hausdorffTowerCondensation L (α + 1) = hausdorffTowerCondensation L α) :
    hausdorffCondensationRank L ≤ α :=
  csInf_le' h

/-- Strict monotonicity before `hausdorffCondensationRank L`: if `α < hausdorffCondensationRank L`,
then `c_{α+1} ≠ c_α`. -/
theorem hausdorffTowerCondensation_succ_ne_of_lt_rank {L : Type u} [LinearOrder L]
    {α : Ordinal.{u}} (h : α < hausdorffCondensationRank L) :
    hausdorffTowerCondensation L (α + 1) ≠ hausdorffTowerCondensation L α :=
  fun heq ↦ h.not_ge (hausdorffCondensationRank_le heq)

/-- If `hausdorffTowerCondensation L α` has a subsingleton quotient, then it stabilizes at `α`. -/
theorem hausdorffTowerCondensation_succ_eq_of_subsingleton {L : Type u} [LinearOrder L]
    {α : Ordinal.{u}} (hsub : Subsingleton (hausdorffTowerCondensation L α).Quotient) :
    hausdorffTowerCondensation L (α + 1) = hausdorffTowerCondensation L α := by
  rw [hausdorffTowerCondensation_succ]
  exact (condenseStep_eq_self_iff_denselyOrdered _).mpr
    ⟨fun a b hab ↦ (hab.ne (Subsingleton.elim a b)).elim⟩

/-- If `hausdorffTowerCondensation L α` has a subsingleton quotient, then
`hausdorffCondensationRank L ≤ α`. -/
theorem hausdorffCondensationRank_le_of_subsingleton {L : Type u} [LinearOrder L]
    {α : Ordinal.{u}} (hsub : Subsingleton (hausdorffTowerCondensation L α).Quotient) :
    hausdorffCondensationRank L ≤ α :=
  hausdorffCondensationRank_le (hausdorffTowerCondensation_succ_eq_of_subsingleton hsub)

/-- Once the Hausdorff tower stabilizes at `α`, it remains constant for all `β ≥ α`. -/
theorem hausdorffTowerCondensation_eq_of_fixedPoint_le {L : Type u} [LinearOrder L]
    {α : Ordinal.{u}}
    (hfix : hausdorffTowerCondensation L (α + 1) = hausdorffTowerCondensation L α) :
    ∀ {β : Ordinal.{u}}, α ≤ β →
      hausdorffTowerCondensation L β = hausdorffTowerCondensation L α := by
  intro β hαβ
  refine Ordinal.limitRecOn β ?_ ?_ ?_ hαβ
  · intro h0
    have hα0 : α = 0 := le_antisymm h0 bot_le
    subst hα0; rfl
  · intro γ ih hαγ
    rcases eq_or_lt_of_le hαγ with heq | hlt
    · rw [← heq]
    · have hle : α ≤ γ := ord_le_add_one.mpr hlt
      rw [hausdorffTowerCondensation_succ, ih hle, ← hausdorffTowerCondensation_succ, hfix]
  · intro lam hlim ih hαlam
    rcases eq_or_lt_of_le hαlam with rfl | hlt
    · rfl
    · refine PaperLib.Order.Condensation.ext fun x y ↦ ⟨fun hrel ↦ ?_, fun hrel ↦ ?_⟩
      · obtain ⟨β, hβ, hβ_rel⟩ := (hausdorffTowerCondensation_limit L hlim).mp hrel
        rcases le_total α β with hαβ | hβα
        · rwa [ih β hβ hαβ] at hβ_rel
        · exact hausdorffTowerCondensation_mono L hβα hβ_rel
      · exact hausdorffTowerCondensation_mono L hlt.le hrel

/-- Order duality preserves Hausdorff condensation rank. -/
theorem hausdorffCondensationRank_dual (L : Type u) [LinearOrder L] :
    hausdorffCondensationRank Lᵒᵈ = hausdorffCondensationRank L := by
  have heq_set :
      {α : Ordinal.{u} |
        hausdorffTowerCondensation Lᵒᵈ (α + 1) = hausdorffTowerCondensation Lᵒᵈ α} =
      {α : Ordinal.{u} |
        hausdorffTowerCondensation L (α + 1) = hausdorffTowerCondensation L α} := by
    ext α
    simp only [Set.mem_ofPred_eq, ← hausdorffTowerCondensation_dual]
    refine ⟨fun h ↦ PaperLib.Order.Condensation.ext fun x y ↦ ?_,
      fun h ↦ congrArg PaperLib.Order.Condensation.dual h⟩
    have := congrArg (fun c : PaperLib.Order.Condensation Lᵒᵈ ↦
      c.r (OrderDual.toDual x) (OrderDual.toDual y)) h
    simpa only [PaperLib.Order.Condensation.dual_rel_iff,
      OrderDual.ofDual_toDual, eq_iff_iff] using this
  rw [hausdorffCondensationRank, hausdorffCondensationRank, heq_set]

/-- Same-universe order isomorphisms preserve Hausdorff condensation rank. -/
theorem OrderIso.hausdorffCondensationRank_eq {L₁ : Type u} {L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) :
    hausdorffCondensationRank L₁ = hausdorffCondensationRank L₂ := by
  have heq_set :
      {α : Ordinal.{u} |
        hausdorffTowerCondensation L₁ (α + 1) = hausdorffTowerCondensation L₁ α} =
      {α : Ordinal.{u} |
        hausdorffTowerCondensation L₂ (α + 1) = hausdorffTowerCondensation L₂ α} := by
    ext α
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [← OrderIso.hausdorffTowerCondensation_congr e (α + 1),
        ← OrderIso.hausdorffTowerCondensation_congr e α, h]
    · intro h
      refine PaperLib.Order.Condensation.ext fun x₁ x₂ ↦ ?_
      have h' := congrArg (fun c : PaperLib.Order.Condensation L₂ ↦ c.r (e x₁) (e x₂)) h
      rw [← OrderIso.hausdorffTowerCondensation_congr e (α + 1),
        ← OrderIso.hausdorffTowerCondensation_congr e α] at h'
      simp only [condensationCongr_rel_iff, e.symm_apply_apply, eq_iff_iff] at h'
      exact h'
  rw [hausdorffCondensationRank, hausdorffCondensationRank, heq_set]

/-- **Hausdorff's Characterization Theorem via Finite-Interval Condensation Rank**:
for any linear order `L : Type u`:
1. `L` is scattered iff some stage of the transfinite finite-interval condensation tower
   collapses to a subsingleton quotient.
2. `L` is scattered iff the tower collapses at `hausdorffCondensationRank L`.
3. `L` is not scattered iff some stage `α` is a nontrivial `condenseStep`-fixed point, whose
   quotient is densely ordered and receives an order embedding of `ℚ`.
4. `hausdorffCondensationRank L = 0` iff `DenselyOrdered L` (with `Subsingleton L →
   hausdorffCondensationRank L = 0`). -/
theorem finiteBlockCondensation_iteratedHausdorff_rank (L : Type u) [LinearOrder L] :
    (IsScatteredLinearOrder L ↔
      ∃ α : Ordinal.{u}, Subsingleton (hausdorffTowerCondensation L α).Quotient) ∧
    (IsScatteredLinearOrder L ↔
      Subsingleton (hausdorffTowerCondensation L (hausdorffCondensationRank L)).Quotient) ∧
    (¬ IsScatteredLinearOrder L ↔
      ∃ α : Ordinal.{u},
        condenseStep (hausdorffTowerCondensation L α) = hausdorffTowerCondensation L α ∧
        Nontrivial (hausdorffTowerCondensation L α).Quotient ∧
        DenselyOrdered (hausdorffTowerCondensation L α).Quotient ∧
        Nonempty (ℚ ↪o (hausdorffTowerCondensation L α).Quotient)) ∧
    (hausdorffCondensationRank L = 0 ↔ DenselyOrdered L) ∧
    (Subsingleton L → hausdorffCondensationRank L = 0) := by
  have hrank_iff : IsScatteredLinearOrder L ↔
      Subsingleton (hausdorffTowerCondensation L (hausdorffCondensationRank L)).Quotient := by
    refine ⟨fun hsc ↦ ?_, isScatteredLinearOrder_of_subsingleton_hausdorffTowerQuotient⟩
    by_contra hnot
    have hne := not_subsingleton_iff_nontrivial.mp hnot
    have hfix : condenseStep (hausdorffTowerCondensation L (hausdorffCondensationRank L)) =
        hausdorffTowerCondensation L (hausdorffCondensationRank L) :=
      (hausdorffTowerCondensation_succ _ _).symm.trans (hausdorffCondensationRank_fixedPoint L)
    exact not_isScatteredLinearOrder_of_fixedPoint_nontrivial _ hfix hne hsc
  have hex_iff : IsScatteredLinearOrder L ↔
      ∃ α : Ordinal.{u}, Subsingleton (hausdorffTowerCondensation L α).Quotient :=
    ⟨fun hsc ↦ ⟨hausdorffCondensationRank L, hrank_iff.mp hsc⟩,
      fun ⟨_, hsub⟩ ↦ isScatteredLinearOrder_of_subsingleton_hausdorffTowerQuotient hsub⟩
  have hnon_iff : ¬ IsScatteredLinearOrder L ↔
      ∃ α : Ordinal.{u},
        condenseStep (hausdorffTowerCondensation L α) = hausdorffTowerCondensation L α ∧
        Nontrivial (hausdorffTowerCondensation L α).Quotient ∧
        DenselyOrdered (hausdorffTowerCondensation L α).Quotient ∧
        Nonempty (ℚ ↪o (hausdorffTowerCondensation L α).Quotient) := by
    refine ⟨fun hnsc ↦ ?_, fun ⟨_, hfix, hne, _, _⟩ ↦
      not_isScatteredLinearOrder_of_fixedPoint_nontrivial _ hfix hne⟩
    have hne := not_subsingleton_iff_nontrivial.mp fun hsub ↦ hnsc (hrank_iff.mpr hsub)
    have hfix : condenseStep (hausdorffTowerCondensation L (hausdorffCondensationRank L)) =
        hausdorffTowerCondensation L (hausdorffCondensationRank L) :=
      (hausdorffTowerCondensation_succ _ _).symm.trans (hausdorffCondensationRank_fixedPoint L)
    obtain ⟨hd, hq, _⟩ := nonempty_rat_orderEmbedding_of_fixedPoint_nontrivial _ hfix hne
    exact ⟨hausdorffCondensationRank L, hfix, hne, hd, hq⟩
  have hrank_zero : hausdorffCondensationRank L = 0 ↔ DenselyOrdered L := by
    have hd_iso : DenselyOrdered (hausdorffTowerCondensation L 0).Quotient ↔ DenselyOrdered L := by
      let e := hausdorffTowerCondensationZeroOrderIso L
      refine ⟨fun _ ↦ ⟨fun x y hxy ↦ ?_⟩, fun _ ↦ ⟨fun a b hab ↦ ?_⟩⟩
      · obtain ⟨m, hm1, hm2⟩ := exists_between (e.symm.strictMono hxy)
        exact ⟨e m, e.symm_apply_lt.mp hm1, e.lt_symm_apply.mp hm2⟩
      · obtain ⟨m, hm1, hm2⟩ := exists_between (e.strictMono hab)
        exact ⟨e.symm m, e.lt_symm_apply.mpr hm1, e.symm_apply_lt.mpr hm2⟩
    refine ⟨fun hr ↦ ?_, fun hd ↦ le_antisymm (hausdorffCondensationRank_le ?_) bot_le⟩
    · have hfix : condenseStep (hausdorffTowerCondensation L 0) =
          hausdorffTowerCondensation L 0 := by
        rw [← hausdorffTowerCondensation_succ, ← hr]; exact hausdorffCondensationRank_fixedPoint L
      exact hd_iso.mp ((condenseStep_eq_self_iff_denselyOrdered _).mp hfix)
    · rw [hausdorffTowerCondensation_succ]
      exact (condenseStep_eq_self_iff_denselyOrdered _).mpr (hd_iso.mpr hd)
  exact ⟨hex_iff, hrank_iff, hnon_iff, hrank_zero,
    fun hsub ↦ hrank_zero.mpr ⟨fun a b hab ↦ (hab.ne (Subsingleton.elim a b)).elim⟩⟩

/-! ### Section 4: Concrete Non-Vacuity and Sharpness Witnesses -/

private lemma finiteIntervalRel_prodLex_int_iff {A : Type*} [LinearOrder A] {p q : A ×ₗ ℤ} :
    FiniteIntervalRel (A ×ₗ ℤ) p q ↔ (ofLex p).1 = (ofLex q).1 := by
  wlog hpq : p ≤ q generalizing p q
  · rw [finiteIntervalRel_comm, eq_comm]; exact this (le_of_not_ge hpq)
  rw [finiteIntervalRel_iff_Icc hpq]
  refine ⟨fun hfin ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hne
    have hlt : (ofLex p).1 < (ofLex q).1 := lt_of_le_of_ne (Prod.Lex.monotone_fst p q hpq) hne
    let f : ℕ → A ×ₗ ℤ := fun n ↦ toLex ((ofLex p).1, (ofLex p).2 + (n : ℤ))
    have hf_inj : Function.Injective f := fun m n h ↦ by
      have h2 := congrArg (fun z : A ×ₗ ℤ ↦ (ofLex z).2) h
      dsimp only [f, ofLex_toLex] at h2; omega
    have hf_mem : ∀ n : ℕ, f n ∈ Set.Icc p q := fun n ↦ by
      rw [Set.mem_Icc, Prod.Lex.le_iff, Prod.Lex.le_iff]
      exact ⟨Or.inr ⟨rfl, by dsimp [f]; omega⟩, Or.inl hlt⟩
    have _ : Infinite ↥(Set.Icc p q) :=
      Infinite.of_injective (fun n ↦ ⟨f n, hf_mem n⟩) fun _ _ h ↦ hf_inj (congrArg Subtype.val h)
    exact (Set.finite_coe_iff.mpr hfin).false
  · have hsub : Set.Icc p q ⊆
        (fun k : ℤ ↦ toLex ((ofLex p).1, k)) '' Set.Icc (ofLex p).2 (ofLex q).2 := by
      intro r hr
      rw [Set.mem_Icc] at hr
      have hr1 : (ofLex r).1 = (ofLex p).1 :=
        le_antisymm ((Prod.Lex.monotone_fst r q hr.2).trans_eq heq.symm)
          (Prod.Lex.monotone_fst p r hr.1)
      have hp_r : (ofLex p).2 ≤ (ofLex r).2 := by
        rcases Prod.Lex.le_iff.mp hr.1 with hlt | ⟨_, h2⟩
        · exact (hlt.ne hr1.symm).elim
        · exact h2
      have hr_q : (ofLex r).2 ≤ (ofLex q).2 := by
        rcases Prod.Lex.le_iff.mp hr.2 with hlt | ⟨_, h2⟩
        · exact (hlt.ne (hr1.trans heq)).elim
        · exact h2
      refine ⟨(ofLex r).2, ⟨hp_r, hr_q⟩, ofLex.injective ?_⟩
      ext <;> simp [hr1]
    exact ((Set.finite_Icc (ofLex p).2 (ofLex q).2).image _).subset hsub

private lemma rank_eq_one_of_le_one {L : Type} [LinearOrder L]
    (hle : hausdorffCondensationRank L ≤ 1)
    (hne : hausdorffTowerCondensation L (0 + 1) ≠ hausdorffTowerCondensation L 0) :
    hausdorffCondensationRank L = 1 := by
  refine le_antisymm hle ?_
  have hpos : 0 < hausdorffCondensationRank L := by
    by_contra! h0
    have heq0 : hausdorffCondensationRank L = 0 := le_antisymm h0 bot_le
    exact hne (heq0 ▸ hausdorffCondensationRank_fixedPoint L)
  simpa [zero_add] using Order.add_one_le_iff.mpr hpos

private lemma tower_ne_zero_one_of_prodLex_int {A : Type} [LinearOrder A] [Zero A] :
    hausdorffTowerCondensation (A ×ₗ ℤ) (0 + 1) ≠
      hausdorffTowerCondensation (A ×ₗ ℤ) 0 := by
  intro heq
  have hrel : (hausdorffTowerCondensation (A ×ₗ ℤ) 1).r
      (toLex ((0 : A), (0 : ℤ))) (toLex ((0 : A), (1 : ℤ))) := by
    rw [hausdorffTowerCondensation_one_rel_iff, finiteIntervalRel_prodLex_int_iff]
    rfl
  rw [zero_add 1] at heq
  rw [heq, hausdorffTowerCondensation_zero_rel_iff] at hrel
  have h2 := congrArg (fun z : A ×ₗ ℤ ↦ (ofLex z).2) hrel
  simp at h2

/-- For `ℤ`, stage `0` quotient is nontrivial, stage `1` quotient collapses to a subsingleton,
and `hausdorffCondensationRank ℤ = 1`. -/
theorem int_hausdorffCondensationRank :
    IsScatteredLinearOrder ℤ ∧
    Nontrivial (hausdorffTowerCondensation ℤ 0).Quotient ∧
    Subsingleton (hausdorffTowerCondensation ℤ 1).Quotient ∧
    hausdorffCondensationRank ℤ = 1 := by
  have hsc : IsScatteredLinearOrder ℤ := ofOrderIsScattered Order.instIsScatteredInt
  have h0_ne : Nontrivial (hausdorffTowerCondensation ℤ 0).Quotient :=
    (hausdorffTowerCondensationZeroOrderIso ℤ).symm.injective.nontrivial
  have h1_sub : Subsingleton (hausdorffTowerCondensation ℤ 1).Quotient := by
    rw [PaperLib.Order.Condensation.subsingleton_quotient_iff]
    intro x y
    rw [hausdorffTowerCondensation_one_rel_iff, finiteIntervalRel_iff]
    exact Set.finite_uIcc x y
  have h0_not_fix : hausdorffTowerCondensation ℤ (0 + 1) ≠ hausdorffTowerCondensation ℤ 0 := by
    intro heq
    have hrel : (hausdorffTowerCondensation ℤ 1).r 0 1 := by
      rw [hausdorffTowerCondensation_one_rel_iff, finiteIntervalRel_iff]
      exact Set.finite_uIcc (0 : ℤ) 1
    rw [zero_add 1] at heq
    rw [heq, hausdorffTowerCondensation_zero_rel_iff] at hrel
    omega
  exact ⟨hsc, h0_ne, h1_sub,
    rank_eq_one_of_le_one (hausdorffCondensationRank_le_of_subsingleton h1_sub) h0_not_fix⟩

/-- For `ℤ ×ₗ ℤ`, the order is scattered, `(c_1).Quotient ≃o ℤ` (nontrivial), `(c_2).Quotient`
collapses to a subsingleton, and `hausdorffCondensationRank (ℤ ×ₗ ℤ) = 2`. -/
theorem intProdLexInt_hausdorffCondensationRank :
    IsScatteredLinearOrder (ℤ ×ₗ ℤ) ∧
    Nonempty ((hausdorffTowerCondensation (ℤ ×ₗ ℤ) 1).Quotient ≃o ℤ) ∧
    Nontrivial (hausdorffTowerCondensation (ℤ ×ₗ ℤ) 1).Quotient ∧
    Subsingleton (hausdorffTowerCondensation (ℤ ×ₗ ℤ) 2).Quotient ∧
    hausdorffCondensationRank (ℤ ×ₗ ℤ) = 2 := by
  have hsc_int : IsScatteredLinearOrder ℤ := ofOrderIsScattered Order.instIsScatteredInt
  let π : (ℤ ×ₗ ℤ) →o ℤ := ⟨fun p ↦ (ofLex p).1, Prod.Lex.monotone_fst⟩
  let e₁ : (hausdorffTowerCondensation (ℤ ×ₗ ℤ) 1).Quotient ≃o ℤ :=
    (hausdorffTowerCondensation (ℤ ×ₗ ℤ) 1).quotientOrderIsoOfSurjective
      π (fun z ↦ ⟨toLex (z, 0), rfl⟩) fun _ _ ↦ by
        rw [hausdorffTowerCondensation_one_rel_iff]
        exact finiteIntervalRel_prodLex_int_iff
  have h2_sub : Subsingleton (hausdorffTowerCondensation (ℤ ×ₗ ℤ) 2).Quotient := by
    rw [PaperLib.Order.Condensation.subsingleton_quotient_iff]
    intro p q
    rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm,
      hausdorffTowerCondensation_succ, condenseStep_rel_iff]
    have himg := finiteIntervalRel_map_iff_of_orderIso e₁
      (x := (hausdorffTowerCondensation (ℤ ×ₗ ℤ) 1).mk p)
      (y := (hausdorffTowerCondensation (ℤ ×ₗ ℤ) 1).mk q)
    rw [finiteIntervalRel_iff, finiteIntervalRel_iff] at himg
    exact himg.mp (Set.finite_uIcc _ _)
  have h1_ne_2 : hausdorffTowerCondensation (ℤ ×ₗ ℤ) (1 + 1) ≠
      hausdorffTowerCondensation (ℤ ×ₗ ℤ) 1 := by
    intro heq
    have hrel : (hausdorffTowerCondensation (ℤ ×ₗ ℤ) 2).r
        (toLex ((0 : ℤ), (0 : ℤ))) (toLex ((1 : ℤ), (0 : ℤ))) :=
      (PaperLib.Order.Condensation.subsingleton_quotient_iff _).mp h2_sub _ _
    rw [← one_add_one_eq_two, heq, hausdorffTowerCondensation_one_rel_iff,
      finiteIntervalRel_prodLex_int_iff] at hrel
    simp at hrel
  have hrank_gt1 : (1 : Ordinal.{0}) < hausdorffCondensationRank (ℤ ×ₗ ℤ) := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with h1 | hlt1
    · exact h1_ne_2 (h1 ▸ hausdorffCondensationRank_fixedPoint (ℤ ×ₗ ℤ))
    · obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (hlt1.trans Ordinal.one_lt_omega0)
      rw [hn, show (1 : Ordinal.{0}) = ((1 : ℕ) : Ordinal.{0}) from Nat.cast_one.symm] at hlt1
      have : n = 0 := by have := Nat.cast_lt.mp hlt1; omega
      subst this
      have hfix := hausdorffCondensationRank_fixedPoint (ℤ ×ₗ ℤ)
      rw [hn] at hfix
      exact tower_ne_zero_one_of_prodLex_int (A := ℤ) hfix
  have hrank_eq : hausdorffCondensationRank (ℤ ×ₗ ℤ) = 2 := by
    refine le_antisymm (hausdorffCondensationRank_le_of_subsingleton h2_sub) ?_
    simpa [one_add_one_eq_two] using Order.add_one_le_iff.mpr hrank_gt1
  exact ⟨hsc_int.prodLex hsc_int, ⟨e₁⟩, e₁.symm.injective.nontrivial, h2_sub, hrank_eq⟩

/-- For `ℚ ×ₗ ℤ`, the order is non-scattered, `(finiteBlockCondensation (ℚ ×ₗ ℤ)).Quotient ≃o ℚ`,
`hausdorffCondensationRank (ℚ ×ₗ ℤ) = 1`, and stage `1` is a nontrivial dense fixed point
embedding `ℚ`. -/
theorem ratProdLexInt_hausdorffCondensationRank :
    ¬ IsScatteredLinearOrder (ℚ ×ₗ ℤ) ∧
    Nonempty ((finiteBlockCondensation (ℚ ×ₗ ℤ)).Quotient ≃o ℚ) ∧
    hausdorffCondensationRank (ℚ ×ₗ ℤ) = 1 ∧
    (condenseStep (hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1) =
      hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1 ∧
      Nontrivial (hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1).Quotient ∧
      DenselyOrdered (hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1).Quotient ∧
      Nonempty (ℚ ↪o (hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1).Quotient)) := by
  let emb_rat : ℚ ↪o ℚ ×ₗ ℤ :=
    OrderEmbedding.ofStrictMono (fun q ↦ toLex (q, (0 : ℤ)))
      fun _ _ hlt ↦ Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
  let π : (ℚ ×ₗ ℤ) →o ℚ := ⟨fun p ↦ (ofLex p).1, Prod.Lex.monotone_fst⟩
  let e_fb : (finiteBlockCondensation (ℚ ×ₗ ℤ)).Quotient ≃o ℚ :=
    (finiteBlockCondensation (ℚ ×ₗ ℤ)).quotientOrderIsoOfSurjective
      π (fun q ↦ ⟨toLex (q, 0), rfl⟩) fun _ _ ↦ by
        rw [finiteBlockCondensation_rel_iff]
        exact finiteIntervalRel_prodLex_int_iff
  let e₁ : (hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1).Quotient ≃o ℚ :=
    (hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1).quotientOrderIsoOfSurjective
      π (fun q ↦ ⟨toLex (q, 0), rfl⟩) fun _ _ ↦ by
        rw [hausdorffTowerCondensation_one_rel_iff]
        exact finiteIntervalRel_prodLex_int_iff
  have hd₁ : DenselyOrdered (hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1).Quotient := by
    refine ⟨fun a b hab ↦ ?_⟩
    obtain ⟨m, hm1, hm2⟩ := exists_between (e₁.strictMono hab)
    exact ⟨e₁.symm m, e₁.lt_symm_apply.mpr hm1, e₁.symm_apply_lt.mpr hm2⟩
  have hfix₁ : condenseStep (hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1) =
      hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1 :=
    (condenseStep_eq_self_iff_denselyOrdered _).mpr hd₁
  have hrank_le : hausdorffCondensationRank (ℚ ×ₗ ℤ) ≤ 1 := by
    refine hausdorffCondensationRank_le ?_
    rw [hausdorffTowerCondensation_succ]
    exact hfix₁
  exact ⟨fun hsc ↦ hsc.false emb_rat, ⟨e_fb⟩,
    rank_eq_one_of_le_one hrank_le (tower_ne_zero_one_of_prodLex_int (A := ℚ)),
    hfix₁, e₁.symm.injective.nontrivial, hd₁, ⟨e₁.symm.toOrderEmbedding⟩⟩

/-- The uncountable well-order `(Ordinal.omega 1 : Ordinal.{0}).ToType` is uncountable, scattered,
and its Hausdorff condensation tower collapses to a subsingleton at some ordinal stage. -/
theorem omega1_hausdorffTower_collapse :
    ¬ Countable (Ordinal.omega 1 : Ordinal.{0}).ToType ∧
    IsScatteredLinearOrder (Ordinal.omega 1 : Ordinal.{0}).ToType ∧
    ∃ α : Ordinal.{0},
      Subsingleton
        (hausdorffTowerCondensation (Ordinal.omega 1 : Ordinal.{0}).ToType α).Quotient := by
  have hcard : Cardinal.aleph0 < #(Ordinal.omega 1 : Ordinal.{0}).ToType := by
    rw [Cardinal.mk_toType, Ordinal.card_omega]
    exact Cardinal.aleph0_lt_aleph_one
  have hunc : ¬ Countable (Ordinal.omega 1 : Ordinal.{0}).ToType :=
    fun _ ↦ hcard.not_ge Cardinal.mk_le_aleph0
  have hsc : IsScatteredLinearOrder (Ordinal.omega 1 : Ordinal.{0}).ToType :=
    IsScatteredLinearOrder.of_wellFoundedLT _
  obtain ⟨α, hsub⟩ := (finiteBlockCondensation_iteratedHausdorff_rank _).1.mp hsc
  exact ⟨hunc, hsc, α, hsub⟩

/- Concrete four-way summary covering `ℤ` (rank `1`), `ℤ ×ₗ ℤ` (rank `2`),
`ℚ ×ₗ ℤ` (non-scattered fixed point at rank `1` with quotient `≃o ℚ`), and the uncountable
well-order `(Ordinal.omega 1 : Ordinal.{0}).ToType`. -/
example :
    (IsScatteredLinearOrder ℤ ∧
      Nontrivial (hausdorffTowerCondensation ℤ 0).Quotient ∧
      Subsingleton (hausdorffTowerCondensation ℤ 1).Quotient ∧
      hausdorffCondensationRank ℤ = 1) ∧
    (IsScatteredLinearOrder (ℤ ×ₗ ℤ) ∧
      Nonempty ((hausdorffTowerCondensation (ℤ ×ₗ ℤ) 1).Quotient ≃o ℤ) ∧
      Nontrivial (hausdorffTowerCondensation (ℤ ×ₗ ℤ) 1).Quotient ∧
      Subsingleton (hausdorffTowerCondensation (ℤ ×ₗ ℤ) 2).Quotient ∧
      hausdorffCondensationRank (ℤ ×ₗ ℤ) = 2) ∧
    (¬ IsScatteredLinearOrder (ℚ ×ₗ ℤ) ∧
      Nonempty ((finiteBlockCondensation (ℚ ×ₗ ℤ)).Quotient ≃o ℚ) ∧
      hausdorffCondensationRank (ℚ ×ₗ ℤ) = 1 ∧
      condenseStep (hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1) =
        hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1 ∧
      Nontrivial (hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1).Quotient ∧
      DenselyOrdered (hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1).Quotient ∧
      Nonempty (ℚ ↪o (hausdorffTowerCondensation (ℚ ×ₗ ℤ) 1).Quotient)) ∧
    (¬ Countable (Ordinal.omega 1 : Ordinal.{0}).ToType ∧
      IsScatteredLinearOrder (Ordinal.omega 1 : Ordinal.{0}).ToType ∧
      ∃ α : Ordinal.{0},
        Subsingleton
          (hausdorffTowerCondensation (Ordinal.omega 1 : Ordinal.{0}).ToType α).Quotient) :=
  ⟨int_hausdorffCondensationRank, intProdLexInt_hausdorffCondensationRank,
    ratProdLexInt_hausdorffCondensationRank, omega1_hausdorffTower_collapse⟩

end

end PaperLib.Order.LinearOrder.ScatteredCondensationTower
