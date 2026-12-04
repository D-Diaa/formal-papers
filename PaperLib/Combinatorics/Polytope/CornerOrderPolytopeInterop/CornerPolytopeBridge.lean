module

public import PaperLib.AlgebraicGeometry.Enumerative.OliveiraCatalan
public import PaperLib.Combinatorics.Enumerative.DyckArea
public import PaperLib.Combinatorics.OrderPolytope.Ehrhart
public import PaperLib.Combinatorics.Permutation.YoungTableauPPartInterop.TableauMajBridge
public import PaperLib.Combinatorics.Young.HookMultiplicity
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Combinatorics.Young.StandardTableau.Corner

import PaperLib.AlgebraicGeometry.Enumerative.LineSchubertDegree
import PaperLib.AlgebraicGeometry.Enumerative.SchubertDegree
import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
import PaperLib.Combinatorics.Derangements.Excedance
import PaperLib.Combinatorics.Enumerative.PPartition
import PaperLib.Combinatorics.OrderPolytope.Basic
import PaperLib.Order.Extension.LinearExtension
import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
import PaperLib.RingTheory.HabiroRing.QAnalogue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.StandardTableau.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Young Corner Fibers, Bounded $P$-Partitions, Order Polytopes, Catalan Ballots, and Ehrhart Bridges

This module establishes canonical interoperability bridges across five combinatorial theories under
standard Lean axioms:

1. **Corner-removal fibers and linear extensions**: characterizes maximal cells of `↥μ.cells` as
   corners `YoungDiagram.IsCorner μ c`, builds `linExtEraseOrderIso`, `linExtCornerFiberEquiv`, and
   `sytCornerFiberEquivLinExtCornerFiber` commuting with `TauCeti.StandardYoungTableau.maxCell`,
   `restrict`, `extend`, and `cornerFiberEquiv`, and proves `standardCount_cornerSum_recurrence`,
   `card_linExt_cornerSum`, and `standardCount_rectangle_succ_succ`.
2. **Bounded $P$-partitions, order polytopes, and hook Ehrhart counts**: constructs
   `pPartitionBoundedCongr`, `pPartitionBoundedEquivOrderPolytopeLattice` into
   `Order.orderPolytopeLatticeSet (OrderDual P) m`, and real dilation embeddings into
   `(m : ℝ) • Order.orderPolytope (OrderDual P)`, proves Stanley's Ehrhart-type linear-extension
   decompositions, and evaluates `pPartitionGenPoly_hookDiagram` and
   `boundedPPartition_hookOrderPolytope` for every hook diagram `hookDiagram (a + 1) b`.
3. **Catalan $(n, n)$ and two-row ballot counts**: establishes `@[simp]` Catalan identities
   `twoRowStandardCount_catalan_simp` and `rectangle_two_standardCount_catalan_simp`, the reflection
   difference `twoRowStandardCount_eq_sub_choose`, and `twoRowStandardCount_eq_ballotCount`.
4. **Ehrhart $h^*$-polynomials and `Order.Extension.LinearExtension` bridges**: identifies
   `Order.LinExt P` with `Equiv.IsLinearExtension` and `Order.jordanHolderSet P ω`, connects
   `Order.linearExtensionLastFiberEquiv` to `cornerFiberEquiv`, and proves that
   `(Order.orderPolytopeHStarPoly (OrderDual ↥μ.cells)).eval 1 = TauCeti.standardCount μ`.
5. **Row multiplicities, `Nat.Partition`, and tabloid multinomial identities**: evaluates
   `YoungDiagram.rowMult` on single-row/column rectangles and proves the tabloid-factorial identity
   `tabloidMultinomial_mul_prod_rowLen_factorial` via `Nat.multinomial`.
-/

public section

namespace Combinatorics.YoungTableauPPartInterop

open scoped Pointwise Polynomial

/-! ### Section 1: Corner-Removal Bijections and Corner-Sum Recurrences -/

/-- A cell of a Young diagram `μ` is maximal in the cell poset `↥μ.cells` if and only if it is a
corner of `μ`. -/
theorem isMax_iff_isCorner {μ : YoungDiagram} (c : ↥μ.cells) :
    IsMax c ↔ YoungDiagram.IsCorner μ c.1 := by
  constructor
  · intro hmax
    rw [YoungDiagram.isCorner_def]
    refine ⟨c.2, fun hright ↦ ?_, fun hbelow ↦ ?_⟩
    · have : c.1.2 + 1 ≤ c.1.2 :=
        (Prod.mk_le_mk.mp (hmax (b := ⟨(c.1.1, c.1.2 + 1), hright⟩)
          (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.le_succ _⟩))).2
      omega
    · have : c.1.1 + 1 ≤ c.1.1 :=
        (Prod.mk_le_mk.mp (hmax (b := ⟨(c.1.1 + 1, c.1.2), hbelow⟩)
          (Prod.mk_le_mk.mpr ⟨Nat.le_succ _, le_rfl⟩))).1
      omega
  · intro hc d hcd
    exact le_of_eq (Subtype.ext (hc.eq_of_le d.2 hcd))

/-- Removing a corner cell `c` from `↥μ.cells` is order-isomorphic to
`↥(YoungDiagram.erase μ c).cells`. -/
def linExtEraseOrderIso {μ : YoungDiagram} {c : ℕ × ℕ} (hc : YoungDiagram.IsCorner μ c) :
    {x : ↥μ.cells // x ≠ ⟨c, hc.mem⟩} ≃o ↥(YoungDiagram.erase μ c).cells where
  toFun x := ⟨x.1.1, hc.mem_erase_iff.mpr ⟨x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩⟩
  invFun d :=
    ⟨⟨d.1, YoungDiagram.mem_of_mem_erase d.2⟩,
      fun h ↦ (hc.mem_erase_iff.mp d.2).2 (congrArg Subtype.val h)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- Underlying coordinate formula for `linExtEraseOrderIso`. -/
@[simp]
theorem linExtEraseOrderIso_apply_val {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (x : {x : ↥μ.cells // x ≠ ⟨c, hc.mem⟩}) :
    (linExtEraseOrderIso hc x : ℕ × ℕ) = x.1.1 := by rfl

/-- Underlying coordinate formula for the inverse of `linExtEraseOrderIso`. -/
@[simp]
theorem linExtEraseOrderIso_symm_apply_val {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (d : ↥(YoungDiagram.erase μ c).cells) :
    (((linExtEraseOrderIso hc).symm d).1 : ℕ × ℕ) = d.1 := by rfl

/-- Fiber bijection between linear extensions of `↥μ.cells` placing the maximum label at a corner
`c` and linear extensions of `↥(YoungDiagram.erase μ c).cells`. -/
noncomputable def linExtCornerFiberEquiv {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) :
    {π : Order.LinExt ↥μ.cells // (π ⟨c, hc.mem⟩).val + 1 = μ.card} ≃
      Order.LinExt ↥(YoungDiagram.erase μ c).cells where
  toFun π :=
    sytEquivYoungPosetLinExt (YoungDiagram.erase μ c)
      (TauCeti.StandardYoungTableau.restrict hc ((sytEquivYoungPosetLinExt μ).symm π.1)
        (by simpa only [sytEquivYoungPosetLinExt_symm_apply_val] using π.2))
  invFun π' :=
    ⟨sytEquivYoungPosetLinExt μ
        (TauCeti.StandardYoungTableau.extend hc
          ((sytEquivYoungPosetLinExt (YoungDiagram.erase μ c)).symm π')),
      by
        rw [sytEquivYoungPosetLinExt_apply_val]
        exact TauCeti.StandardYoungTableau.extend_apply_self hc _⟩
  left_inv π := by
    apply Subtype.ext
    cases π with
    | mk π₀ hπ =>
      cases π₀ with
      | mk e he =>
        congr 1
        ext d
        rw [sytEquivYoungPosetLinExt_apply_val]
        by_cases hd : d.1 = c
        · have heq : d = ⟨c, hc.mem⟩ := Subtype.ext hd
          subst heq
          rw [TauCeti.StandardYoungTableau.extend_apply_val_of_eq hc _ _ rfl]
          exact (Nat.eq_sub_of_add_eq hπ).symm
        · rw [TauCeti.StandardYoungTableau.extend_apply_val_of_ne hc _ d hd]
          dsimp only
          rw [Equiv.symm_apply_apply, TauCeti.StandardYoungTableau.restrict_apply_val,
            sytEquivYoungPosetLinExt_symm_apply_val]
  right_inv π' := by
    cases π' with
    | mk e he =>
      ext d
      have hd : d.1 ≠ c := (hc.mem_erase_iff.mp d.2).2
      rw [sytEquivYoungPosetLinExt_apply_val, TauCeti.StandardYoungTableau.restrict_apply_val,
        sytEquivYoungPosetLinExt_symm_apply_val, sytEquivYoungPosetLinExt_apply_val,
        TauCeti.StandardYoungTableau.extend_apply_val_of_ne hc _ _ hd,
        sytEquivYoungPosetLinExt_symm_apply_val]

/-- Value formula for `linExtCornerFiberEquiv` on every non-erased cell. -/
@[simp]
theorem linExtCornerFiberEquiv_apply_val {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c)
    (π : {π : Order.LinExt ↥μ.cells // (π ⟨c, hc.mem⟩).val + 1 = μ.card})
    (d : ↥(YoungDiagram.erase μ c).cells) :
    (linExtCornerFiberEquiv hc π d : ℕ) =
      (π.1 ⟨d.1, YoungDiagram.mem_of_mem_erase d.2⟩ : ℕ) := by
  change (sytEquivYoungPosetLinExt (YoungDiagram.erase μ c)
    (TauCeti.StandardYoungTableau.restrict hc ((sytEquivYoungPosetLinExt μ).symm π.1) _) d : ℕ) = _
  rw [sytEquivYoungPosetLinExt_apply_val, TauCeti.StandardYoungTableau.restrict_apply_val,
    sytEquivYoungPosetLinExt_symm_apply_val]

/-- Inverse value formula for `linExtCornerFiberEquiv` at the corner cell `c`. -/
@[simp]
theorem linExtCornerFiberEquiv_symm_apply_val_of_eq {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (π' : Order.LinExt ↥(YoungDiagram.erase μ c).cells)
    (d : ↥μ.cells) (hd : d.1 = c) :
    (((linExtCornerFiberEquiv hc).symm π').1 d : ℕ) = μ.card - 1 := by
  change (sytEquivYoungPosetLinExt μ (TauCeti.StandardYoungTableau.extend hc
    ((sytEquivYoungPosetLinExt (YoungDiagram.erase μ c)).symm π')) d : ℕ) = _
  rw [sytEquivYoungPosetLinExt_apply_val, TauCeti.StandardYoungTableau.extend_apply_val_of_eq hc
    _ d hd]

/-- Inverse value formula for `linExtCornerFiberEquiv` at every cell distinct from `c`. -/
@[simp]
theorem linExtCornerFiberEquiv_symm_apply_val_of_ne {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (π' : Order.LinExt ↥(YoungDiagram.erase μ c).cells)
    (d : ↥μ.cells) (hd : d.1 ≠ c) :
    (((linExtCornerFiberEquiv hc).symm π').1 d : ℕ) =
      (π' ⟨d.1, hc.mem_erase_iff.mpr ⟨d.2, hd⟩⟩ : ℕ) := by
  change (sytEquivYoungPosetLinExt μ (TauCeti.StandardYoungTableau.extend hc
    ((sytEquivYoungPosetLinExt (YoungDiagram.erase μ c)).symm π')) d : ℕ) = _
  rw [sytEquivYoungPosetLinExt_apply_val, TauCeti.StandardYoungTableau.extend_apply_val_of_ne hc
    _ d hd, sytEquivYoungPosetLinExt_symm_apply_val]

/-- The inverse fiber map places the maximum label `μ.card - 1` at the corner cell `c`. -/
theorem linExtCornerFiberEquiv_symm_apply_self {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (π' : Order.LinExt ↥(YoungDiagram.erase μ c).cells) :
    (((linExtCornerFiberEquiv hc).symm π').1 ⟨c, hc.mem⟩ : ℕ) + 1 = μ.card :=
  ((linExtCornerFiberEquiv hc).symm π').2

/-- Compatibility of `linExtCornerFiberEquiv` with `TauCeti.StandardYoungTableau.restrict`. -/
theorem linExtCornerFiberEquiv_eq_restrict_val {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : TauCeti.StandardYoungTableau μ)
    (π : Order.LinExt ↥μ.cells) (hTπ : ∀ x : ↥μ.cells, (π x : ℕ) = (T x : ℕ))
    (hT : (T ⟨c, hc.mem⟩).val + 1 = μ.card) (d : ↥(YoungDiagram.erase μ c).cells) :
    (linExtCornerFiberEquiv hc ⟨π, by simpa only [hTπ] using hT⟩ d : ℕ) =
      (TauCeti.StandardYoungTableau.restrict hc T hT d : ℕ) := by
  rw [linExtCornerFiberEquiv_apply_val, hTπ, TauCeti.StandardYoungTableau.restrict_apply_val]

/-- Compatibility of `(linExtCornerFiberEquiv hc).symm` with
`TauCeti.StandardYoungTableau.extend`. -/
theorem linExtCornerFiberEquiv_symm_eq_extend_val {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T' : TauCeti.StandardYoungTableau (YoungDiagram.erase μ c))
    (π' : Order.LinExt ↥(YoungDiagram.erase μ c).cells)
    (hTπ : ∀ x : ↥(YoungDiagram.erase μ c).cells, (π' x : ℕ) = (T' x : ℕ)) (d : ↥μ.cells) :
    (((linExtCornerFiberEquiv hc).symm π').1 d : ℕ) =
      (TauCeti.StandardYoungTableau.extend hc T' d : ℕ) := by
  by_cases hd : d.1 = c
  · rw [linExtCornerFiberEquiv_symm_apply_val_of_eq hc π' d hd,
      TauCeti.StandardYoungTableau.extend_apply_val_of_eq hc T' d hd]
  · rw [linExtCornerFiberEquiv_symm_apply_val_of_ne hc π' d hd,
      TauCeti.StandardYoungTableau.extend_apply_val_of_ne hc T' d hd, hTπ]

/-- Equivalence between the corner fiber of standard Young tableaux and the corner fiber of
linear extensions, factoring `TauCeti.StandardYoungTableau.cornerFiberEquiv` through
`linExtCornerFiberEquiv`. -/
noncomputable def sytCornerFiberEquivLinExtCornerFiber {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) :
    {T : TauCeti.StandardYoungTableau μ // (T ⟨c, hc.mem⟩).val + 1 = μ.card} ≃
      {π : Order.LinExt ↥μ.cells // (π ⟨c, hc.mem⟩).val + 1 = μ.card} :=
  (TauCeti.StandardYoungTableau.cornerFiberEquiv hc).trans
    ((sytEquivYoungPosetLinExt (YoungDiagram.erase μ c)).trans (linExtCornerFiberEquiv hc).symm)

/-- Commutation law between `linExtCornerFiberEquiv` and
`TauCeti.StandardYoungTableau.cornerFiberEquiv`: transporting along
`sytCornerFiberEquivLinExtCornerFiber` preserves every cell label after corner removal. -/
theorem linExtCornerFiberEquiv_comp_sytCornerFiberEquiv {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c)
    (T : {T : TauCeti.StandardYoungTableau μ // (T ⟨c, hc.mem⟩).val + 1 = μ.card})
    (d : ↥(YoungDiagram.erase μ c).cells) :
    (linExtCornerFiberEquiv hc (sytCornerFiberEquivLinExtCornerFiber hc T) d : ℕ) =
      (TauCeti.StandardYoungTableau.cornerFiberEquiv hc T d : ℕ) := by
  simp only [sytCornerFiberEquivLinExtCornerFiber, Equiv.trans_apply, Equiv.apply_symm_apply,
    sytEquivYoungPosetLinExt_apply_val]

/-- Corner fibers of linear extensions and standard Young tableaux have equal cardinality. -/
theorem card_linExtCornerFiber_eq_card_sytCornerFiber {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) :
    Fintype.card {π : Order.LinExt ↥μ.cells // (π ⟨c, hc.mem⟩).val + 1 = μ.card} =
      Fintype.card {T : TauCeti.StandardYoungTableau μ // (T ⟨c, hc.mem⟩).val + 1 = μ.card} :=
  Fintype.card_congr (sytCornerFiberEquivLinExtCornerFiber hc).symm

/-- The unique cell carrying the maximum label of a standard Young tableau coincides with the
preimage of `μ.card - 1` under the corresponding linear extension. -/
theorem maxCell_eq_linExt_last {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : TauCeti.StandardYoungTableau μ) (π : Order.LinExt ↥μ.cells)
    (hTπ : ∀ c : ↥μ.cells, (π c : ℕ) = (T c : ℕ)) :
    T.maxCell hμ =
      (π.toEquiv.symm ⟨μ.card - 1, by rw [Fintype.card_coe]; exact Nat.sub_lt hμ Nat.one_pos⟩).1 :=
  by
  have hlt : μ.card - 1 < Fintype.card ↥μ.cells := by
    rw [Fintype.card_coe]
    exact Nat.sub_lt hμ Nat.one_pos
  set x : ↥μ.cells := π.toEquiv.symm ⟨μ.card - 1, hlt⟩
  have hx : (π x : ℕ) = μ.card - 1 := by simp [x]
  have hTx : (T x).val + 1 = μ.card := by
    have := hTπ x
    omega
  exact (TauCeti.StandardYoungTableau.maxCell_eq_iff hμ T x.2).mpr hTx

/-- The maximum-label cell of a nonempty standard Young tableau lies in `YoungDiagram.corners μ`. -/
theorem maxCell_mem_corners {μ : YoungDiagram} (hμ : 0 < μ.card)
    (T : TauCeti.StandardYoungTableau μ) :
    T.maxCell hμ ∈ YoungDiagram.corners μ :=
  YoungDiagram.mem_corners.mpr (TauCeti.StandardYoungTableau.isCorner_maxCell hμ T)

/-- Corner-sum recurrence for `TauCeti.standardCount` on any Young diagram `μ` (empty or
nonempty). -/
theorem standardCount_cornerSum_recurrence (μ : YoungDiagram) :
    TauCeti.standardCount μ =
      if 0 < μ.card then
        ∑ c ∈ YoungDiagram.corners μ, TauCeti.standardCount (YoungDiagram.erase μ c)
      else 1 := by
  split_ifs with hμ
  · exact TauCeti.standardCount_eq_sum_corners hμ
  · refine TauCeti.standardCount_eq_one_of_colLen_le_one ?_
    by_contra hgt
    have hmem : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    exact hμ (Finset.card_pos.mpr ⟨(0, 0), hmem⟩)

/-- Corner-sum recurrence for `TauCeti.standardCount` on any nonempty Young diagram. -/
theorem standardCount_eq_sum_corners_of_pos {μ : YoungDiagram} (hμ : 0 < μ.card) :
    TauCeti.standardCount μ =
      ∑ c ∈ YoungDiagram.corners μ, TauCeti.standardCount (YoungDiagram.erase μ c) :=
  TauCeti.standardCount_eq_sum_corners hμ

/-- Corner-sum recurrence for linear extension counts `Fintype.card (Order.LinExt ↥μ.cells)`. -/
theorem card_linExt_cornerSum (μ : YoungDiagram) :
    Fintype.card (Order.LinExt ↥μ.cells) =
      if 0 < μ.card then
        ∑ c ∈ YoungDiagram.corners μ,
          Fintype.card (Order.LinExt ↥(YoungDiagram.erase μ c).cells)
      else 1 := by
  rw [card_linExt_youngCells_eq_standardCount, standardCount_cornerSum_recurrence]
  split_ifs
  · exact Finset.sum_congr rfl fun c _ ↦ (card_linExt_youngCells_eq_standardCount _).symm
  · rfl

/-- A nonempty rectangle `(r + 1) × (s + 1)` has `(r, s)` as its unique corner. -/
theorem corners_rectangle_succ_succ (r s : ℕ) :
    YoungDiagram.corners (YoungDiagram.rectangle (r + 1) (s + 1)) = {(r, s)} := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, YoungDiagram.mem_rectangle_iff,
    Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Unique-corner reduction for the standard tableau count of a nonempty rectangle. -/
theorem standardCount_rectangle_succ_succ (r s : ℕ) :
    TauCeti.standardCount (YoungDiagram.rectangle (r + 1) (s + 1)) =
      TauCeti.standardCount (YoungDiagram.erase (YoungDiagram.rectangle (r + 1) (s + 1)) (r, s)) :=
  by
  have hpos : 0 < (YoungDiagram.rectangle (r + 1) (s + 1)).card := by
    rw [YoungDiagram.card_rectangle]
    exact Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos s)
  rw [standardCount_eq_sum_corners_of_pos hpos, corners_rectangle_succ_succ, Finset.sum_singleton]

/-! ### Section 2: Bounded $P$-Partitions, Order Polytopes, and Hook Ehrhart Evaluation -/

private lemma pPartitionBounded_ext {P : Type*} [Preorder P] {m : ℕ}
    {σ₁ σ₂ : Order.PPartitionBounded P m} (h : ∀ x : P, σ₁ x = σ₂ x) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; congr; funext x; exact h x

/-- Canonical bijection between $m$-bounded natural $P$-partitions on `P` and lattice points of the
$m$-th dilation of the dual order polytope `Order.orderPolytopeLatticeSet (OrderDual P) m`. -/
def pPartitionBoundedEquivOrderPolytopeLattice (P : Type*) [PartialOrder P] (m : ℕ) :
    Order.PPartitionBounded P m ≃ Order.orderPolytopeLatticeSet (OrderDual P) m where
  toFun σ :=
    ⟨fun x ↦ (σ (OrderDual.ofDual x) : ℤ), by
      rw [Order.mem_orderPolytopeLatticeSet]
      refine ⟨fun x ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (σ.le_bound _)⟩, fun i j hij ↦ ?_⟩
      exact Int.ofNat_le.mpr
        ((Order.isNaturalPPartition_iff_antitone.mp σ.isNaturalPPartition) hij)⟩
  invFun z :=
    { toFun := fun x ↦ (z.1 (OrderDual.toDual x)).toNat
      isNaturalPPartition' := by
        rw [Order.isNaturalPPartition_def]
        intro x y hxy
        exact Int.toNat_le_toNat
          ((Order.mem_orderPolytopeLatticeSet.mp z.2).2 (show OrderDual.toDual y ≤
            OrderDual.toDual x from le_of_lt hxy))
      le_bound' := fun x ↦
        Int.toNat_le.mpr ((Order.mem_orderPolytopeLatticeSet.mp z.2).1 _).2 }
  left_inv σ := pPartitionBounded_ext fun x ↦ Int.toNat_natCast (σ x)
  right_inv z := Subtype.ext (funext fun x ↦
    Int.toNat_of_nonneg ((Order.mem_orderPolytopeLatticeSet.mp z.2).1 x).1)

/-- Forward evaluation formula for `pPartitionBoundedEquivOrderPolytopeLattice`. -/
@[simp]
theorem pPartitionBoundedEquivOrderPolytopeLattice_apply (P : Type*) [PartialOrder P] (m : ℕ)
    (σ : Order.PPartitionBounded P m) (x : OrderDual P) :
    (pPartitionBoundedEquivOrderPolytopeLattice P m σ : OrderDual P → ℤ) x =
      (σ (OrderDual.ofDual x) : ℤ) := by rfl

/-- Inverse evaluation formula for `pPartitionBoundedEquivOrderPolytopeLattice`. -/
@[simp]
theorem pPartitionBoundedEquivOrderPolytopeLattice_symm_apply (P : Type*) [PartialOrder P] (m : ℕ)
    (z : Order.orderPolytopeLatticeSet (OrderDual P) m) (x : P) :
    (pPartitionBoundedEquivOrderPolytopeLattice P m).symm z x =
      (z.1 (OrderDual.toDual x)).toNat := by rfl

/-- Exact cardinality bridge between $m$-bounded $P$-partitions and dual order-polytope lattice
points. -/
theorem card_pPartitionBounded_eq_orderPolytopeLatticeCount (P : Type*) [PartialOrder P]
    [Fintype P] (m : ℕ) :
    Fintype.card (Order.PPartitionBounded P m) =
      Order.orderPolytopeLatticeCount (OrderDual P) m := by
  rw [Order.orderPolytopeLatticeCount_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (pPartitionBoundedEquivOrderPolytopeLattice P m)

/-- Every $m$-bounded $P$-partition embeds as a real point in the $m$-dilated dual order polytope
`(m : ℝ) • Order.orderPolytope (OrderDual P)`. -/
theorem pPartitionBounded_mem_dilated_orderPolytope {P : Type*} [PartialOrder P] {m : ℕ}
    (σ : Order.PPartitionBounded P m) :
    (fun x : OrderDual P ↦ (σ (OrderDual.ofDual x) : ℝ)) ∈
      (m : ℝ) • Order.orderPolytope (OrderDual P) := by
  have hsmul := Order.mem_orderPolytopeLatticeSet_iff_mem_smul.mp
    (pPartitionBoundedEquivOrderPolytopeLattice P m σ).2
  simpa only [pPartitionBoundedEquivOrderPolytopeLattice_apply, Int.cast_natCast] using hsmul

/-- For positive `m`, normalizing an $m$-bounded $P$-partition by `m` produces a point of the unit
dual order polytope `Order.orderPolytope (OrderDual P)`. -/
theorem pPartitionBounded_div_mem_orderPolytope {P : Type*} [PartialOrder P] {m : ℕ}
    (hm : 0 < m) (σ : Order.PPartitionBounded P m) :
    (fun x : OrderDual P ↦ (σ (OrderDual.ofDual x) : ℝ) / (m : ℝ)) ∈
      Order.orderPolytope (OrderDual P) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Order.mem_orderPolytope]
  refine ⟨fun x ↦ ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hmR),
      (div_le_one hmR).mpr (Nat.cast_le.mpr (σ.le_bound _))⟩, fun _ _ hij ↦
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((Order.isNaturalPPartition_iff_antitone.mp σ.isNaturalPPartition) hij))
      (le_of_lt hmR)⟩

/-- Transport of $m$-bounded $P$-partitions along an order isomorphism `e : P ≃o Q`. -/
def pPartitionBoundedCongr {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) (m : ℕ) :
    Order.PPartitionBounded P m ≃ Order.PPartitionBounded Q m where
  toFun σ :=
    { toFun := fun y ↦ σ (e.symm y)
      isNaturalPPartition' := by
        rw [Order.isNaturalPPartition_def]
        intro x y hxy
        exact (Order.isNaturalPPartition_iff_antitone.mp σ.isNaturalPPartition)
          (le_of_lt (e.symm.strictMono hxy))
      le_bound' := fun y ↦ σ.le_bound (e.symm y) }
  invFun τ :=
    { toFun := fun x ↦ τ (e x)
      isNaturalPPartition' := by
        rw [Order.isNaturalPPartition_def]
        intro x y hxy
        exact (Order.isNaturalPPartition_iff_antitone.mp τ.isNaturalPPartition)
          (le_of_lt (e.strictMono hxy))
      le_bound' := fun x ↦ τ.le_bound (e x) }
  left_inv σ := pPartitionBounded_ext fun x ↦ by simp
  right_inv τ := pPartitionBounded_ext fun y ↦ by simp

/-- Forward evaluation formula for `pPartitionBoundedCongr`. -/
@[simp]
theorem pPartitionBoundedCongr_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (m : ℕ) (σ : Order.PPartitionBounded P m) (y : Q) :
    pPartitionBoundedCongr e m σ y = σ (e.symm y) := by rfl

/-- Inverse evaluation formula for `pPartitionBoundedCongr`. -/
@[simp]
theorem pPartitionBoundedCongr_symm_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (m : ℕ) (τ : Order.PPartitionBounded Q m) (x : P) :
    (pPartitionBoundedCongr e m).symm τ x = τ (e x) := by rfl

/-- Order isomorphisms preserve the $q$-generating polynomial `Order.pPartitionGenPoly`. -/
theorem pPartitionGenPoly_congr {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (e : P ≃o Q) (m : ℕ) :
    Order.pPartitionGenPoly P m = Order.pPartitionGenPoly Q m := by
  rw [Order.pPartitionGenPoly_def, Order.pPartitionGenPoly_def]
  refine Fintype.sum_equiv (pPartitionBoundedCongr e m) _ _ fun σ ↦ ?_
  congr 1
  rw [Order.PPartitionBounded.weight_def, Order.PPartitionBounded.weight_def]
  exact Fintype.sum_equiv e.toEquiv (fun x ↦ σ x) (fun y ↦ pPartitionBoundedCongr e m σ y)
    fun x ↦ by simp

/-- Transposing cells of a Young diagram maps `Order.orderPolytope ↥μ.cells` bijectively onto
`Order.orderPolytope ↥μ.transpose.cells`. -/
theorem orderPolytope_youngTranspose_image (μ : YoungDiagram) :
    (fun x : ↥μ.cells → ℝ ↦ fun c : ↥μ.transpose.cells ↦ x (μ.transposeCellsEquiv c)) ''
      Order.orderPolytope ↥μ.cells = Order.orderPolytope ↥μ.transpose.cells := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Order.mem_orderPolytope] at hx ⊢
    refine ⟨fun c ↦ hx.1 (μ.transposeCellsEquiv c), ?_⟩
    rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ hle
    rcases Prod.mk_le_mk.mp hle with ⟨ha, hb⟩
    refine hx.2 ?_
    rw [YoungDiagram.transposeCellsEquiv_apply, YoungDiagram.transposeCellsEquiv_apply]
    exact Prod.mk_le_mk.mpr ⟨hb, ha⟩
  · intro hy
    refine ⟨fun c : ↥μ.cells ↦ y (μ.transposeCellsEquiv.symm c), ?_, funext fun c ↦ by simp⟩
    rw [Order.mem_orderPolytope] at hy ⊢
    refine ⟨fun c ↦ hy.1 (μ.transposeCellsEquiv.symm c), ?_⟩
    rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ hle
    rcases Prod.mk_le_mk.mp hle with ⟨ha, hb⟩
    refine hy.2 ?_
    rw [YoungDiagram.transposeCellsEquiv_symm_apply, YoungDiagram.transposeCellsEquiv_symm_apply]
    exact Prod.mk_le_mk.mpr ⟨hb, ha⟩

/-- Stanley's Ehrhart-type linear-extension decomposition for the cardinality of bounded
$P$-partitions, valid for every finite poset `P` (including empty posets). -/
theorem pPartitionBounded_ehrhart_decomposition {P : Type*} [PartialOrder P] [Fintype P]
    (π : Order.LinExt P) (m : ℕ) :
    Fintype.card (Order.PPartitionBounded P m) =
      ∑ σ : Order.LinExt P,
        (Fintype.card P + m - (π.relPerm σ).descentCount).choose (Fintype.card P) := by
  by_cases hne : Nonempty P
  · exact Order.card_pPartitionBounded_eq_sum_choose π m
  · have : IsEmpty P := not_nonempty_iff.mp hne
    have hcard0 : Fintype.card P = 0 := Fintype.card_eq_zero
    have hsub : Subsingleton (Order.LinExt P) := ⟨fun a b ↦ by
      cases a; cases b; congr; ext x; exact isEmptyElim x⟩
    have : Unique (Order.LinExt P) := uniqueOfSubsingleton π
    rw [Order.card_pPartitionBounded_of_isEmpty, Fintype.sum_unique]
    simp only [hcard0, Nat.choose_zero_right]

/-- Stanley's $q$-Ehrhart decomposition of `Order.pPartitionGenPoly P m` into Gaussian $q$-binomials
weighted by `Order.linExtMajPoly`. -/
theorem pPartitionGenPoly_ehrhart_qDecomposition {P : Type*} [PartialOrder P] [Fintype P]
    [Nonempty P] (π : Order.LinExt P) (m : ℕ) :
    Order.pPartitionGenPoly P m =
      ∑ i ∈ Finset.range (Fintype.card P),
        QAnalogue.polyQBinom ℤ (Fintype.card P + m - i) (Fintype.card P) *
          Order.linExtMajPoly π i :=
  Order.pPartitionGenPoly_eq_sum_qBinom π m

/-- Ehrhart lattice-point count of the dual order polytope as a sum over linear extensions of
`P`. -/
theorem orderPolytopeLatticeCount_dual_eq_sum_linExt {P : Type*} [PartialOrder P] [Fintype P]
    (π : Order.LinExt P) (m : ℕ) :
    Order.orderPolytopeLatticeCount (OrderDual P) m =
      ∑ σ : Order.LinExt P,
        (Fintype.card P + m - (π.relPerm σ).descentCount).choose (Fintype.card P) := by
  rw [← card_pPartitionBounded_eq_orderPolytopeLatticeCount]
  exact pPartitionBounded_ehrhart_decomposition π m

/-- Ehrhart lattice-point count of the dual Young cell order polytope as a sum over linear
extensions of `↥μ.cells`. -/
theorem orderPolytopeLatticeCount_youngCells_eq_sum_linExt (μ : YoungDiagram)
    (π : Order.LinExt ↥μ.cells) (m : ℕ) :
    Order.orderPolytopeLatticeCount (OrderDual ↥μ.cells) m =
      ∑ σ : Order.LinExt ↥μ.cells,
        (μ.card + m - (π.relPerm σ).descentCount).choose μ.card := by
  rw [orderPolytopeLatticeCount_dual_eq_sum_linExt π m]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Fintype.card_coe]

/-- The number of $m$-bounded $P$-partitions on the chain `Fin n` is `(n + m).choose n`. -/
theorem card_pPartitionBounded_fin (n m : ℕ) :
    Fintype.card (Order.PPartitionBounded (Fin n) m) = (n + m).choose n := by
  have h1 := Order.pPartitionGenPoly_eval_one (Fin n) m
  rw [Order.pPartitionGenPoly_fin, QAnalogue.polyQBinom_eval_one] at h1
  exact Int.ofNat.inj h1.symm

private lemma hookDiagram_root_mem (a b : ℕ) : (0, 0) ∈ hookDiagram (a + 1) b :=
  mem_hookDiagram.mpr ⟨Nat.zero_lt_succ b, Nat.zero_lt_succ a, Or.inl rfl⟩

private lemma hookDiagram_arm_mem (a b : ℕ) (j : Fin a) :
    (0, j.1 + 1) ∈ hookDiagram (a + 1) b :=
  mem_hookDiagram.mpr ⟨Nat.zero_lt_succ b, Nat.succ_lt_succ j.2, Or.inl rfl⟩

private lemma hookDiagram_leg_mem (a b : ℕ) (i : Fin b) :
    (i.1 + 1, 0) ∈ hookDiagram (a + 1) b :=
  mem_hookDiagram.mpr ⟨Nat.succ_lt_succ i.2, Nat.zero_lt_succ a, Or.inr rfl⟩

private def hookCellsEquivSum (a b : ℕ) :
    ↥(hookDiagram (a + 1) b).cells ≃ Unit ⊕ (Fin a ⊕ Fin b) where
  toFun c :=
    if h1 : c.1.1 = 0 then
      if h2 : c.1.2 = 0 then Sum.inl ()
      else Sum.inr (Sum.inl ⟨c.1.2 - 1, by
        have hm := (mem_hookDiagram.mp c.2).2.1; omega⟩)
    else Sum.inr (Sum.inr ⟨c.1.1 - 1, by
      have hm := (mem_hookDiagram.mp c.2).1; omega⟩)
  invFun
    | Sum.inl () => ⟨(0, 0), hookDiagram_root_mem a b⟩
    | Sum.inr (Sum.inl j) => ⟨(0, j.1 + 1), hookDiagram_arm_mem a b j⟩
    | Sum.inr (Sum.inr i) => ⟨(i.1 + 1, 0), hookDiagram_leg_mem a b i⟩
  left_inv c := by
    have hm := mem_hookDiagram.mp c.2
    rcases c with ⟨⟨r, s⟩, hc⟩
    by_cases h1 : r = 0
    · by_cases h2 : s = 0
      · simp [h1, h2]
      · simp only [h1, ↓reduceDIte, h2, Subtype.mk.injEq, Prod.mk.injEq, true_and]
        omega
    · have h2 : s = 0 := hm.2.2.resolve_left h1
      simp only [h1, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
      exact ⟨by omega, h2.symm⟩
  right_inv s := by rcases s with ⟨⟩ | j | i <;> simp

private def hookPPartitionEquiv (a b m : ℕ) :
    Order.PPartitionBounded ↥(hookDiagram (a + 1) b).cells m ≃
      Σ k : Fin (m + 1), Order.PPartitionBounded (Fin a) k.1 × Order.PPartitionBounded (Fin b) k.1
    where
  toFun σ :=
    have hanti := Order.isNaturalPPartition_iff_antitone.mp σ.isNaturalPPartition
    let k : Fin (m + 1) :=
      ⟨σ ⟨(0, 0), hookDiagram_root_mem a b⟩, Nat.lt_succ_of_le (σ.le_bound _)⟩
    let α : Order.PPartitionBounded (Fin a) k.1 :=
      { toFun := fun j ↦ σ ⟨(0, j.1 + 1), hookDiagram_arm_mem a b j⟩
        isNaturalPPartition' := Order.isNaturalPPartition_iff_antitone.mpr fun j₁ j₂ hj ↦
          hanti (show (⟨(0, j₁.1 + 1), _⟩ : ↥(hookDiagram (a + 1) b).cells) ≤
            ⟨(0, j₂.1 + 1), _⟩ from Prod.mk_le_mk.mpr ⟨le_rfl, Nat.succ_le_succ hj⟩)
        le_bound' := fun j ↦
          hanti (show (⟨(0, 0), _⟩ : ↥(hookDiagram (a + 1) b).cells) ≤
            ⟨(0, j.1 + 1), _⟩ from Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩) }
    let β : Order.PPartitionBounded (Fin b) k.1 :=
      { toFun := fun i ↦ σ ⟨(i.1 + 1, 0), hookDiagram_leg_mem a b i⟩
        isNaturalPPartition' := Order.isNaturalPPartition_iff_antitone.mpr fun i₁ i₂ hi ↦
          hanti (show (⟨(i₁.1 + 1, 0), _⟩ : ↥(hookDiagram (a + 1) b).cells) ≤
            ⟨(i₂.1 + 1, 0), _⟩ from Prod.mk_le_mk.mpr ⟨Nat.succ_le_succ hi, le_rfl⟩)
        le_bound' := fun i ↦
          hanti (show (⟨(0, 0), _⟩ : ↥(hookDiagram (a + 1) b).cells) ≤
            ⟨(i.1 + 1, 0), _⟩ from Prod.mk_le_mk.mpr ⟨Nat.zero_le _, le_rfl⟩) }
    ⟨k, α, β⟩
  invFun p :=
    { toFun := fun c ↦
        if h1 : c.1.1 = 0 then
          if h2 : c.1.2 = 0 then p.1.1
          else p.2.1 ⟨c.1.2 - 1, by have hm := (mem_hookDiagram.mp c.2).2.1; omega⟩
        else p.2.2 ⟨c.1.1 - 1, by have hm := (mem_hookDiagram.mp c.2).1; omega⟩
      isNaturalPPartition' := Order.isNaturalPPartition_iff_antitone.mpr <| by
        rintro ⟨⟨r₁, s₁⟩, hc₁⟩ ⟨⟨r₂, s₂⟩, hc₂⟩ hle
        have hm₁ := mem_hookDiagram.mp hc₁
        have hm₂ := mem_hookDiagram.mp hc₂
        rcases Prod.mk_le_mk.mp hle with ⟨hr, hs⟩
        by_cases hr₁ : r₁ = 0
        · by_cases hs₁ : s₁ = 0
          · simp only [hr₁, hs₁, ↓reduceDIte]
            split_ifs
            · exact le_rfl
            · exact p.2.1.le_bound _
            · exact p.2.2.le_bound _
          · have hs₂ : s₂ ≠ 0 := by omega
            have hr₂ : r₂ = 0 := hm₂.2.2.resolve_right hs₂
            simp only [hr₁, hs₁, hr₂, hs₂, ↓reduceDIte]
            exact (Order.isNaturalPPartition_iff_antitone.mp p.2.1.isNaturalPPartition)
              (show (⟨s₁ - 1, by omega⟩ : Fin a) ≤ ⟨s₂ - 1, by omega⟩ from
                Nat.sub_le_sub_right hs 1)
        · have hr₂ : r₂ ≠ 0 := by omega
          simp only [hr₁, hr₂, ↓reduceDIte]
          exact (Order.isNaturalPPartition_iff_antitone.mp p.2.2.isNaturalPPartition)
            (show (⟨r₁ - 1, by omega⟩ : Fin b) ≤ ⟨r₂ - 1, by omega⟩ from
              Nat.sub_le_sub_right hr 1)
      le_bound' := fun c ↦ by
        have hk : p.1.1 ≤ m := Nat.lt_succ_iff.mp p.1.2
        split_ifs
        · exact hk
        · exact le_trans (p.2.1.le_bound _) hk
        · exact le_trans (p.2.2.le_bound _) hk }
  left_inv σ := pPartitionBounded_ext fun ⟨⟨r, s⟩, hc⟩ ↦ by
    have hm := mem_hookDiagram.mp hc
    by_cases hr : r = 0
    · by_cases hs : s = 0
      · subst hr; subst hs; simp
      · subst hr
        simp only [↓reduceDIte, hs]
        congr 1
        apply Subtype.ext
        exact Prod.ext rfl (by dsimp only; omega)
    · have hs : s = 0 := hm.2.2.resolve_left hr
      subst hs
      simp only [hr, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      exact Prod.ext (by dsimp only; omega) rfl
  right_inv p := by
    rcases p with ⟨k, α, β⟩
    refine Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Prod.ext ?_ ?_))
    · exact pPartitionBounded_ext fun j ↦ by simp
    · exact pPartitionBounded_ext fun i ↦ by simp

private lemma hookPPartitionEquiv_weight (a b m : ℕ)
    (σ : Order.PPartitionBounded ↥(hookDiagram (a + 1) b).cells m) :
    σ.weight =
      (hookPPartitionEquiv a b m σ).1.1 +
        (hookPPartitionEquiv a b m σ).2.1.weight +
        (hookPPartitionEquiv a b m σ).2.2.weight := by
  rw [Order.PPartitionBounded.weight_def, Order.PPartitionBounded.weight_def,
    Order.PPartitionBounded.weight_def]
  rw [Fintype.sum_equiv (hookCellsEquivSum a b) _
    (fun s ↦ σ ((hookCellsEquivSum a b).symm s)) fun c ↦ by simp]
  simp [Fintype.sum_sum_type, hookCellsEquivSum, hookPPartitionEquiv, add_assoc]

/-- Exact Gaussian $q$-binomial formula for the bounded $P$-partition generating polynomial of a
hook Young diagram `hookDiagram (a + 1) b`. -/
theorem pPartitionGenPoly_hookDiagram (a b m : ℕ) :
    Order.pPartitionGenPoly ↥(hookDiagram (a + 1) b).cells m =
      ∑ k ∈ Finset.range (m + 1),
        (Polynomial.X : Polynomial ℤ) ^ k *
          QAnalogue.polyQBinom ℤ (a + k) a *
          QAnalogue.polyQBinom ℤ (b + k) b := by
  rw [Order.pPartitionGenPoly_def]
  rw [Fintype.sum_equiv (hookPPartitionEquiv a b m) _
    (fun p ↦ (Polynomial.X : Polynomial ℤ) ^ (p.1.1 + p.2.1.weight + p.2.2.weight))
    fun σ ↦ by rw [hookPPartitionEquiv_weight]]
  rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (f := fun k ↦
    ∑ p : Order.PPartitionBounded (Fin a) k × Order.PPartitionBounded (Fin b) k,
      (Polynomial.X : Polynomial ℤ) ^ (k + p.1.weight + p.2.weight))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Order.pPartitionGenPoly_fin a k, ← Order.pPartitionGenPoly_fin b k,
    Order.pPartitionGenPoly_def, Order.pPartitionGenPoly_def, Fintype.sum_prod_type]
  simp only [pow_add, mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Bounded $P$-partition and order-polytope Ehrhart lattice-point formula for every hook Young
diagram `hookDiagram (a + 1) b`. -/
theorem boundedPPartition_hookOrderPolytope (a b m : ℕ) :
    Fintype.card (Order.PPartitionBounded ↥(hookDiagram (a + 1) b).cells m) =
      Order.orderPolytopeLatticeCount (OrderDual ↥(hookDiagram (a + 1) b).cells) m ∧
    Order.orderPolytopeLatticeCount (OrderDual ↥(hookDiagram (a + 1) b).cells) m =
      ∑ k ∈ Finset.range (m + 1), (a + k).choose a * (b + k).choose b := by
  have h1 :=
    card_pPartitionBounded_eq_orderPolytopeLatticeCount
      ↥(hookDiagram (a + 1) b).cells m
  refine ⟨h1, ?_⟩
  rw [← h1, Fintype.card_congr (hookPPartitionEquiv a b m), Fintype.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (f := fun k ↦
    Fintype.card (Order.PPartitionBounded (Fin a) k × Order.PPartitionBounded (Fin b) k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.card_prod, card_pPartitionBounded_fin, card_pPartitionBounded_fin]

/-! ### Section 3: Catalan $(n, n)$ and Two-Row Ballot Counts -/

/-- The standard Young tableau count of the equal two-row diagram `(n, n)` is the `n`-th Catalan
number. -/
@[simp]
theorem twoRowStandardCount_catalan_simp (n : ℕ) :
    TauCeti.standardCount (YoungDiagram.twoRowDiagram n n) = catalan n := by
  rw [YoungDiagram.twoRowDiagram_boxTop n, TauCeti.standardCount_boxTop_two_eq_catalan n]

/-- The `2 × n` rectangular Young diagram coincides with `YoungDiagram.twoRowDiagram n n`. -/
theorem rectangle_two_eq_twoRowDiagram (n : ℕ) :
    YoungDiagram.rectangle 2 n = YoungDiagram.twoRowDiagram n n := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_rectangle_iff,
    YoungDiagram.mem_twoRowDiagram_iff, min_self]
  omega

/-- The standard Young tableau count of the `2 × n` rectangle is the `n`-th Catalan number. -/
@[simp]
theorem rectangle_two_standardCount_catalan_simp (n : ℕ) :
    TauCeti.standardCount (YoungDiagram.rectangle 2 n) = catalan n := by
  rw [rectangle_two_eq_twoRowDiagram, twoRowStandardCount_catalan_simp]

/-- The number of linear extensions of the equal two-row diagram `(n, n)` is the `n`-th Catalan
number. -/
theorem card_linExt_twoRowDiagram_self_eq_catalan (n : ℕ) :
    Fintype.card (Order.LinExt ↥(YoungDiagram.twoRowDiagram n n).cells) = catalan n := by
  rw [card_linExt_youngCells_eq_standardCount, twoRowStandardCount_catalan_simp]

/-- Two-row ballot formula for `TauCeti.standardCount (YoungDiagram.twoRowDiagram p q)` when
`q ≤ p`. -/
theorem twoRowStandardCount_ballot_formula {p q : ℕ} (hpq : q ≤ p) :
    TauCeti.standardCount (YoungDiagram.twoRowDiagram p q) =
      (p + 1 - q) * (p + q).choose q / (p + 1) := by
  rw [YoungDiagram.standardCount_twoRowDiagram hpq, mul_comm]

/-- Reflection-principle difference formula $\binom{p+q}{q} - \binom{p+q}{q-1}$ for two-row
standard Young tableaux with `1 ≤ q ≤ p`. -/
theorem twoRowStandardCount_eq_sub_choose {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q) :
    TauCeti.standardCount (YoungDiagram.twoRowDiagram p q) =
      (p + q).choose q - (p + q).choose (q - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
  simp only [Nat.succ_eq_add_one] at hpq ⊢
  have hmul := YoungDiagram.standardCount_twoRowDiagram_mul_succ hpq
  have hchoose : (p + (r + 1)).choose (r + 1) * (r + 1) = (p + (r + 1)).choose r * (p + 1) := by
    have h1 := Nat.choose_succ_right_eq (p + r + 1) r
    have hsub : p + r + 1 - r = p + 1 := by omega
    rw [hsub] at h1
    simpa only [Nat.add_assoc] using h1
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos p)
  rw [hmul, Nat.sub_mul, Nat.add_sub_cancel, ← hchoose, ← Nat.mul_sub]

/-- Exact identification between two-row standard Young tableau counts and Dyck-path ballot
numbers `DyckWord.ballotCount`. -/
theorem twoRowStandardCount_eq_ballotCount {n k : ℕ} (hk : k ≤ n) :
    TauCeti.standardCount (YoungDiagram.twoRowDiagram n (n - k)) =
      DyckWord.ballotCount (n + 1) (k + 1) := by
  rw [twoRowStandardCount_ballot_formula (Nat.sub_le n k),
    DyckWord.ballotCount_eq_mul_div (Nat.succ_pos k) (Nat.succ_le_succ hk)]
  have h1 : n + 1 - (n - k) = k + 1 := by omega
  have h2 : 2 * (n + 1) - (k + 1) - 1 = n + (n - k) := by omega
  have h3 : n + 1 - (k + 1) = n - k := by omega
  rw [h1, h2, h3]

/-- Catalan ballot difference formula for `(n, n)` standard Young tableaux with `1 ≤ n`. -/
theorem twoRowStandardCount_catalan_ballot_sub {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.standardCount (YoungDiagram.twoRowDiagram n n) =
      (2 * n).choose n - (2 * n).choose (n - 1) := by
  rw [twoRowStandardCount_eq_sub_choose le_rfl hn, two_mul]

/-- Central-binomial quotient formula for `(n, n)` standard Young tableaux. -/
theorem twoRowStandardCount_catalan_div (n : ℕ) :
    TauCeti.standardCount (YoungDiagram.twoRowDiagram n n) = (2 * n).choose n / (n + 1) := by
  rw [twoRowStandardCount_catalan_simp, catalan_eq_centralBinom_div,
    Nat.centralBinom_eq_two_mul_choose]

/-! ### Section 4: Ehrhart $h^*$-Polynomials and `Order.Extension.LinearExtension` Bridges -/

/-- Canonical equivalence between `Order.LinExt P` (`PPartition`) and the `IsLinearExtension`
subtype of `Order.Extension.LinearExtension`. -/
def linExtEquivLinearExtension (P : Type*) [PartialOrder P] [Fintype P] :
    Order.LinExt P ≃ {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} where
  toFun π :=
    ⟨π.toEquiv.symm,
      Equiv.isLinearExtension_iff_strictMono_symm.mpr
        (by simpa only [Equiv.symm_symm] using π.strictMono)⟩
  invFun e :=
    ⟨e.1.symm, fun _ _ h ↦ Equiv.isLinearExtension_iff_strictMono_symm.mp e.2 h⟩
  left_inv π := by cases π; congr
  right_inv e := by rcases e with ⟨e, he⟩; ext i; rfl

/-- Evaluation formula for the inverse of `linExtEquivLinearExtension`. -/
@[simp]
theorem linExtEquivLinearExtension_apply_symm {P : Type*} [PartialOrder P] [Fintype P]
    (π : Order.LinExt P) (x : P) :
    ((linExtEquivLinearExtension P π).1.symm x : ℕ) = (π x : ℕ) := by rfl

/-- Evaluation formula for `(linExtEquivLinearExtension P).symm`. -/
@[simp]
theorem linExtEquivLinearExtension_symm_apply {P : Type*} [PartialOrder P] [Fintype P]
    (e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}) (x : P) :
    ((linExtEquivLinearExtension P).symm e x : ℕ) = (e.1.symm x : ℕ) := by rfl

/-- Cardinality of `Order.LinExt P` coincides with `Order.linearExtensionCount P`. -/
theorem card_linExt_eq_linearExtensionCount (P : Type*) [PartialOrder P] [Fintype P] :
    Fintype.card (Order.LinExt P) = Order.linearExtensionCount P := by
  rw [Order.linearExtensionCount_eq_natCard P, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (linExtEquivLinearExtension P)

/-- Direct equivalence between `TauCeti.StandardYoungTableau μ` and `IsLinearExtension` maps
`Fin |μ| ≃ ↥μ.cells`. -/
def sytEquivYoungLinearExtension (μ : YoungDiagram) :
    TauCeti.StandardYoungTableau μ ≃
      {e : Fin (Fintype.card ↥μ.cells) ≃ ↥μ.cells // e.IsLinearExtension} :=
  (sytEquivYoungPosetLinExt μ).trans (linExtEquivLinearExtension ↥μ.cells)

/-- Forward evaluation formula for `sytEquivYoungLinearExtension`. -/
@[simp]
theorem sytEquivYoungLinearExtension_apply_symm (μ : YoungDiagram)
    (T : TauCeti.StandardYoungTableau μ) (c : ↥μ.cells) :
    ((sytEquivYoungLinearExtension μ T).1.symm c : ℕ) = (T c : ℕ) := by
  rw [sytEquivYoungLinearExtension, Equiv.trans_apply, linExtEquivLinearExtension_apply_symm,
    sytEquivYoungPosetLinExt_apply_val]

/-- Inverse evaluation formula for `sytEquivYoungLinearExtension`. -/
@[simp]
theorem sytEquivYoungLinearExtension_symm_apply_val (μ : YoungDiagram)
    (e : {e : Fin (Fintype.card ↥μ.cells) ≃ ↥μ.cells // e.IsLinearExtension}) (c : ↥μ.cells) :
    ((sytEquivYoungLinearExtension μ).symm e c : ℕ) = (e.1.symm c : ℕ) := by
  rw [sytEquivYoungLinearExtension, Equiv.symm_trans_apply, sytEquivYoungPosetLinExt_symm_apply_val,
    linExtEquivLinearExtension_symm_apply]

/-- Commutation law between `Order.linearExtensionLastFiberEquiv` on the maximal corner cell `c`
and `TauCeti.StandardYoungTableau.restrict`. -/
theorem linearExtensionLastFiberEquiv_syt_compat {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c)
    (T : {T : TauCeti.StandardYoungTableau μ // (T ⟨c, hc.mem⟩).val + 1 = μ.card}) :
    let h0 : 0 < Fintype.card ↥μ.cells := Fintype.card_pos_iff.mpr ⟨⟨c, hc.mem⟩⟩
    let hu : IsMax (⟨c, hc.mem⟩ : ↥μ.cells) := (isMax_iff_isCorner ⟨c, hc.mem⟩).mpr hc
    let eT : {e : {e : Fin (Fintype.card ↥μ.cells) ≃ ↥μ.cells // e.IsLinearExtension} //
        e.1 ⟨Fintype.card ↥μ.cells - 1, Nat.sub_lt h0 zero_lt_one⟩ = ⟨c, hc.mem⟩} :=
      ⟨sytEquivYoungLinearExtension μ T.1, by
        rw [← Equiv.eq_symm_apply]
        apply Fin.ext
        have hcard : (T.1 ⟨c, hc.mem⟩).val + 1 = μ.card := T.2
        dsimp only
        rw [sytEquivYoungLinearExtension_apply_symm, Fintype.card_coe]
        exact (Nat.eq_sub_of_add_eq hcard).symm⟩
    ∀ d : ↥(YoungDiagram.erase μ c).cells,
      (((linExtEraseOrderIso hc).linearExtensionEquiv
        (Order.linearExtensionLastFiberEquiv h0 hu eT)).1.symm d : ℕ) =
          (TauCeti.StandardYoungTableau.restrict hc T.1 T.2 d : ℕ) := by
  intro h0 hu eT d
  set e' := (linExtEraseOrderIso hc).linearExtensionEquiv
    (Order.linearExtensionLastFiberEquiv h0 hu eT)
  set T' := TauCeti.StandardYoungTableau.restrict hc T.1 T.2
  have hid : ((e'.1.symm d : Fin (Fintype.card ↥(YoungDiagram.erase μ c).cells)) : ℕ) =
      (T' d : ℕ) ↔
      e'.1 ⟨(T' d : ℕ), by rw [Fintype.card_coe]; exact (T' d).2⟩ = d := by
    constructor
    · intro h
      have hfin : e'.1.symm d = ⟨(T' d : ℕ), by rw [Fintype.card_coe]; exact (T' d).2⟩ :=
        Fin.ext h
      rw [← hfin, Equiv.apply_symm_apply]
    · intro h
      exact congrArg Fin.val ((Equiv.symm_apply_eq e'.1).mpr h.symm)
  rw [hid]
  apply Subtype.ext
  have h1 := OrderIso.coe_linearExtensionEquiv_apply (linExtEraseOrderIso hc)
    (Order.linearExtensionLastFiberEquiv h0 hu eT)
    ⟨(T' d : ℕ), by rw [Fintype.card_coe]; exact (T' d).2⟩
  rw [h1]
  change ((Order.linearExtensionLastFiberEquiv h0 hu eT).1 _).1 = d.1
  rw [Order.coe_linearExtensionLastFiberEquiv_apply]
  have hlt : (T' d : ℕ) < Fintype.card ↥μ.cells := by
    rw [Fintype.card_coe]
    change (T' d : ℕ) < μ.card
    rw [← hc.card_erase]
    exact Nat.lt_succ_of_lt (T' d).2
  have heT : eT.1.1 ⟨(T' d : ℕ), hlt⟩ = ⟨d.1, YoungDiagram.mem_of_mem_erase d.2⟩ := by
    rw [← Equiv.eq_symm_apply]
    apply Fin.ext
    dsimp only
    change (T' d : ℕ) = ((sytEquivYoungLinearExtension μ T.1).1.symm
      ⟨d.1, YoungDiagram.mem_of_mem_erase d.2⟩ : ℕ)
    rw [sytEquivYoungLinearExtension_apply_symm]
    exact TauCeti.StandardYoungTableau.restrict_apply_val hc T.1 T.2 d
  exact congrArg Subtype.val heT

/-- For any natural labeling `ω : P ≃ Fin (Fintype.card P)`, `Order.LinExt P` bijects
with the Jordan–Hölder set `Order.jordanHolderSet P ω`. -/
def linExtEquivJordanHolderSet {P : Type*} [PartialOrder P] [Fintype P]
    {ω : P ≃ Fin (Fintype.card P)} (_hω : Order.IsNaturalLabeling ω) :
    Order.LinExt P ≃ Order.jordanHolderSet P ω where
  toFun σ :=
    ⟨σ.toEquiv.symm.trans ω,
      Order.mem_jordanHolderSet.mpr fun i j hij ↦ by
        simpa [Equiv.symm_trans_apply] using σ.strictMono hij⟩
  invFun τ :=
    { toEquiv := ω.trans τ.1.symm
      strictMono' := fun i j hij ↦ Order.mem_jordanHolderSet.mp τ.2 hij }
  left_inv σ := by
    cases σ
    ext x
    simp
  right_inv τ := by
    apply Subtype.ext
    ext i
    simp

/-- Evaluation formula for `linExtEquivJordanHolderSet`. -/
@[simp]
theorem linExtEquivJordanHolderSet_apply_coe {P : Type*} [PartialOrder P] [Fintype P]
    {ω : P ≃ Fin (Fintype.card P)} (hω : Order.IsNaturalLabeling ω)
    (σ : Order.LinExt P) (i : Fin (Fintype.card P)) :
    (linExtEquivJordanHolderSet hω σ : Equiv.Perm (Fin (Fintype.card P))) i =
      ω (σ.toEquiv.symm i) := by rfl

/-- Evaluation formula for `(linExtEquivJordanHolderSet hω).symm`. -/
@[simp]
theorem linExtEquivJordanHolderSet_symm_apply_val {P : Type*} [PartialOrder P] [Fintype P]
    {ω : P ≃ Fin (Fintype.card P)} (hω : Order.IsNaturalLabeling ω)
    (τ : Order.jordanHolderSet P ω) (x : P) :
    ((linExtEquivJordanHolderSet hω).symm τ x : ℕ) = (τ.1.symm (ω x) : ℕ) := by rfl

/-- Evaluating `Order.posetEulerianPoly P ω` at `1` counts the linear extensions of `P`. -/
theorem eval_one_posetEulerianPoly {P : Type*} [PartialOrder P] [Fintype P]
    {ω : P ≃ Fin (Fintype.card P)} (hω : Order.IsNaturalLabeling ω) :
    (Order.posetEulerianPoly P ω).eval 1 = (Fintype.card (Order.LinExt P) : ℝ) := by
  rw [Order.posetEulerianPoly_def]
  change (Polynomial.evalRingHom (1 : ℝ))
    (∑ σ ∈ Order.jordanHolderSet P ω, Polynomial.X ^ σ.descentCount) = _
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (linExtEquivJordanHolderSet hω).symm

/-- Every coefficient of `Order.orderPolytopeHStarPoly P` equals the evaluation at `1` of the
corresponding `Order.linExtMajPoly π j`. -/
theorem coeff_orderPolytopeHStarPoly_eq_eval_one_linExtMajPoly {P : Type*} [PartialOrder P]
    [Fintype P] (π : Order.LinExt P) (j : ℕ) :
    (Order.orderPolytopeHStarPoly P).coeff j = (((Order.linExtMajPoly π j).eval 1 : ℤ) : ℝ) := by
  let ω := Order.naturalLabeling P
  have hω : Order.IsNaturalLabeling ω := Order.isNaturalLabeling_naturalLabeling P
  let π₀ : Order.LinExt P := ⟨ω, fun _ _ hij ↦ hω hij⟩
  have hrel : ∀ σ : Order.LinExt P,
      π₀.relPerm σ = (linExtEquivJordanHolderSet hω σ : Equiv.Perm (Fin (Fintype.card P))) :=
    fun σ ↦ by ext i; rw [Order.LinExt.relPerm_apply]; rfl
  rw [Order.orderPolytopeHStarPoly_eq_canonicalPosetEulerianPoly,
    Order.canonicalPosetEulerianPoly_def,
    Order.coeff_posetEulerianPoly, Order.linExtMajPoly_eq π π₀ j, Order.linExtMajPoly_eval_one]
  norm_cast
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine (Fintype.card_congr ?_).symm
  exact
    { toFun := fun ⟨σ, hσ⟩ ↦
        ⟨(linExtEquivJordanHolderSet hω σ : Equiv.Perm (Fin (Fintype.card P))),
          Finset.mem_filter.mpr ⟨(linExtEquivJordanHolderSet hω σ).2, by
            rw [← hrel]
            exact (Finset.mem_filter.mp hσ).2⟩⟩
      invFun := fun ⟨τ, hτ⟩ ↦
        ⟨(linExtEquivJordanHolderSet hω).symm ⟨τ, (Finset.mem_filter.mp hτ).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hrel, Equiv.apply_symm_apply]
            exact (Finset.mem_filter.mp hτ).2⟩⟩
      left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext ((linExtEquivJordanHolderSet hω).symm_apply_apply σ)
      right_inv := fun ⟨τ, hτ⟩ ↦ by
        have h := congrArg Subtype.val
          ((linExtEquivJordanHolderSet hω).apply_symm_apply ⟨τ, (Finset.mem_filter.mp hτ).1⟩)
        exact Subtype.ext h }

/-- The normalized Ehrhart volume `(Order.orderPolytopeHStarPoly (OrderDual ↥μ.cells)).eval 1`
of the dual Young cell order polytope equals `TauCeti.standardCount μ`. -/
theorem eval_one_orderPolytopeHStarPoly_dual_youngCells (μ : YoungDiagram) :
    (Order.orderPolytopeHStarPoly (OrderDual ↥μ.cells)).eval 1 =
      (TauCeti.standardCount μ : ℝ) := by
  rw [Order.orderPolytopeHStarPoly_eq_canonicalPosetEulerianPoly,
    Order.canonicalPosetEulerianPoly_def,
    eval_one_posetEulerianPoly (Order.isNaturalLabeling_naturalLabeling (OrderDual ↥μ.cells)),
    Fintype.card_congr linExtOrderDual.symm, card_linExt_youngCells_eq_standardCount]

/-- The Ehrhart $h^*$-polynomial of the dual order polytope of a single-row diagram
`YoungDiagram.rectangle 1 n` is `1`. -/
theorem orderPolytopeHStarPoly_singleRow (n : ℕ) :
    Order.orderPolytopeHStarPoly (OrderDual ↥(YoungDiagram.rectangle 1 n).cells) = 1 := by
  have hcol : (YoungDiagram.rectangle 1 n).colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_rectangle, YoungDiagram.detColProfile_def]; split_ifs <;> omega
  let f : Fin (YoungDiagram.rectangle 1 n).card ≃o Fin n :=
    ⟨finCongr (by rw [YoungDiagram.card_rectangle, one_mul]), Iff.rfl⟩
  let eDual : OrderDual ↥(YoungDiagram.rectangle 1 n).cells ≃o OrderDual (Fin n) :=
    ((singleRowCellsOrderIso (YoungDiagram.rectangle 1 n) hcol).trans f).dual
  let π₀ : Order.LinExt (OrderDual ↥(YoungDiagram.rectangle 1 n).cells) :=
    (linExtOrderIsoCongr eDual).symm (linExtOrderDual (Order.LinExt.fin n))
  ext j
  rw [coeff_orderPolytopeHStarPoly_eq_eval_one_linExtMajPoly π₀ j,
    linExtMajPoly_orderIso eDual.symm (linExtOrderDual (Order.LinExt.fin n)) π₀ j]
  have hfin : Order.linExtMajPoly (linExtOrderDual (Order.LinExt.fin n)) j =
      if j = 0 then 1 else 0 := by
    rw [linExtMajPoly_orderDual_reversal (Order.LinExt.fin n)
      (linExtOrderDual (Order.LinExt.fin n)) j, linExtMajPoly_fin]
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [hj]
  rw [hfin]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [Polynomial.coeff_one, hj]

/-! ### Section 5: Row Multiplicities, `Nat.Partition`, and Tabloid Multinomial Identities -/

/-- The single-row rectangle `YoungDiagram.rectangle 1 n` coincides with `hookDiagram n 0`. -/
theorem rectangle_one_eq_hookDiagram (n : ℕ) :
    YoungDiagram.rectangle 1 n = hookDiagram n 0 := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_rectangle_iff, mem_hookDiagram]
  omega

/-- Row multiplicity vector of the single-row diagram `YoungDiagram.rectangle 1 n`. -/
theorem rowMult_rectangle_one (n k : ℕ) :
    (YoungDiagram.rectangle 1 n).rowMult k = if n = 0 then 0 else if k = n then 1 else 0 := by
  rw [YoungDiagram.rowMult_def, YoungDiagram.colLen_rectangle, YoungDiagram.detColProfile_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    simp only [hpos, ↓reduceIte, Finset.range_one, Finset.filter_singleton,
      YoungDiagram.rowLen_rectangle, Nat.zero_lt_one, hn]
    by_cases hk : k = n
    · subst hk; simp
    · simp [hk, Ne.symm hk]

/-- Row multiplicity vector of the single-column diagram `YoungDiagram.rectangle n 1`. -/
theorem rowMult_rectangle_col_one (n k : ℕ) :
    (YoungDiagram.rectangle n 1).rowMult k = if k = 1 then n else 0 := by
  rw [YoungDiagram.rowMult_def, YoungDiagram.colLen_rectangle, YoungDiagram.detColProfile_def]
  simp only [Nat.zero_lt_one, ↓reduceIte]
  have hcongr : (Finset.range n).filter (fun i ↦ (YoungDiagram.rectangle n 1).rowLen i = k) =
      (Finset.range n).filter (fun _ ↦ 1 = k) := by
    refine Finset.filter_congr fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [YoungDiagram.rowLen_rectangle, hi]
  rw [hcongr]
  by_cases hk : k = 1
  · subst hk; simp
  · simp [hk, Ne.symm hk]

/-- Summing row multiplicities over all positive row lengths `1 ≤ k ≤ μ.rowLen 0` yields
`μ.colLen 0`. -/
theorem sum_rowMult_eq_colLen_zero (μ : YoungDiagram) :
    ∑ k ∈ Finset.Icc 1 (μ.rowLen 0), μ.rowMult k = μ.colLen 0 := by
  simp_rw [YoungDiagram.rowMult_def]
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.Icc 1 (μ.rowLen 0)).biUnion (fun k ↦
        (Finset.range (μ.colLen 0)).filter fun i ↦ μ.rowLen i = k) = Finset.range (μ.colLen 0) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, _, hi, _⟩; exact hi
      · intro hi
        have hpos : 0 < μ.rowLen i :=
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
        have hle : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i i.zero_le
        exact ⟨μ.rowLen i, ⟨hpos, hle⟩, hi, rfl⟩
    rw [hunion, Finset.card_range]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter] at hi₁ hi₂
    exact hab (hi₁.2.symm.trans hi₂.2)

/-- Weighted sum of row multiplicities recovers `μ.card`. -/
theorem sum_mul_rowMult_eq_card (μ : YoungDiagram) :
    ∑ k ∈ Finset.Icc 1 (μ.rowLen 0), k * μ.rowMult k = μ.card := by
  have hrow : μ.card = ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i :=
    μ.card_eq_sum_range_rowLen le_rfl
  rw [hrow, ← Finset.sum_fiberwise_of_maps_to (g := μ.rowLen) (t := Finset.Icc 1 (μ.rowLen 0))
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi)), μ.rowLen_anti 0 i i.zero_le⟩)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ i ∈ (Finset.range (μ.colLen 0)).filter (fun i ↦ μ.rowLen i = k), μ.rowLen i =
      ∑ _i ∈ (Finset.range (μ.colLen 0)).filter (fun i ↦ μ.rowLen i = k), k :=
    Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, YoungDiagram.rowMult_def]

/-- Exact natural-number tabloid multinomial identity for every Young diagram `μ`:
`Nat.multinomial (Finset.range (μ.colLen 0)) μ.rowLen * ∏ r, (μ.rowLen r)! = μ.card!`. -/
theorem tabloidMultinomial_mul_prod_rowLen_factorial (μ : YoungDiagram) :
    Nat.multinomial (Finset.range (μ.colLen 0)) μ.rowLen *
        (∏ r ∈ Finset.range (μ.colLen 0), (μ.rowLen r).factorial) = μ.card.factorial := by
  rw [mul_comm, Nat.multinomial_spec, ← μ.card_eq_sum_range_rowLen le_rfl]

/-- The tabloid multinomial coefficient of a single-row diagram `YoungDiagram.rectangle 1 n` is
`1`. -/
theorem multinomial_singleRow (n : ℕ) :
    Nat.multinomial (Finset.range ((YoungDiagram.rectangle 1 n).colLen 0))
      (YoungDiagram.rectangle 1 n).rowLen = 1 := by
  rw [YoungDiagram.colLen_rectangle, YoungDiagram.detColProfile_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.multinomial_empty]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    simp only [hpos, ↓reduceIte, Finset.range_one, Nat.multinomial_singleton]

/-- The tabloid multinomial coefficient of a single-column diagram `YoungDiagram.rectangle n 1`
is `n!`. -/
theorem multinomial_singleCol (n : ℕ) :
    Nat.multinomial (Finset.range ((YoungDiagram.rectangle n 1).colLen 0))
      (YoungDiagram.rectangle n 1).rowLen = n.factorial := by
  have hspec := tabloidMultinomial_mul_prod_rowLen_factorial (YoungDiagram.rectangle n 1)
  have hcard : (YoungDiagram.rectangle n 1).card = n := by
    rw [YoungDiagram.card_rectangle, mul_one]
  have hprod : ∏ r ∈ Finset.range ((YoungDiagram.rectangle n 1).colLen 0),
      ((YoungDiagram.rectangle n 1).rowLen r).factorial = 1 := by
    rw [YoungDiagram.colLen_rectangle, YoungDiagram.detColProfile_def]
    split_ifs
    · refine Finset.prod_eq_one fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      simp [YoungDiagram.rowLen_rectangle, hr]
    · simp
  rw [hcard, hprod, mul_one] at hspec
  exact hspec

/-- For every single-row diagram `YoungDiagram.rectangle 1 n`, the standard Young tableau count is
`1` and the number of $m$-bounded $P$-partitions is `(n + m).choose n`. -/
theorem singleRowStandardCount_and_pPartitionBounded (n m : ℕ) :
    TauCeti.standardCount (YoungDiagram.rectangle 1 n) = 1 ∧
      Fintype.card (Order.PPartitionBounded ↥(YoungDiagram.rectangle 1 n).cells m) =
        (n + m).choose n := by
  have hcol : (YoungDiagram.rectangle 1 n).colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_rectangle, YoungDiagram.detColProfile_def]; split_ifs <;> omega
  refine ⟨TauCeti.standardCount_eq_one_of_colLen_le_one hcol, ?_⟩
  let f : Fin (YoungDiagram.rectangle 1 n).card ≃o Fin n :=
    ⟨finCongr (by rw [YoungDiagram.card_rectangle, one_mul]), Iff.rfl⟩
  let e : ↥(YoungDiagram.rectangle 1 n).cells ≃o Fin n :=
    (singleRowCellsOrderIso (YoungDiagram.rectangle 1 n) hcol).trans f
  rw [Fintype.card_congr (pPartitionBoundedCongr e m), card_pPartitionBounded_fin]

/-! ### Section 6: Non-Degenerate Positive and Negative Witnesses -/

/-- Non-degenerate positive witnesses verifying the Catalan `(3, 3)` count, hook order-polytope
Ehrhart count for `hookDiagram 2 1` at `m = 2`, normalized Ehrhart volume on `twoRowDiagram 2 2`,
and tabloid multinomial values at `n = 4`. -/
theorem cornerPolytopeBridge_positive_witness :
    TauCeti.standardCount (YoungDiagram.twoRowDiagram 3 3) = 5 ∧
      Order.orderPolytopeLatticeCount (OrderDual ↥(hookDiagram 2 1).cells) 2 = 14 ∧
      (Order.orderPolytopeHStarPoly (OrderDual ↥(YoungDiagram.twoRowDiagram 2 2).cells)).eval 1 =
        (2 : ℝ) ∧
      Nat.multinomial (Finset.range ((YoungDiagram.rectangle 4 1).colLen 0))
        (YoungDiagram.rectangle 4 1).rowLen = 24 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twoRowStandardCount_catalan_div]
    decide
  · rw [(boundedPPartition_hookOrderPolytope 1 1 2).2]
    decide
  · have hc : TauCeti.standardCount (YoungDiagram.twoRowDiagram 2 2) = 2 := by
      rw [twoRowStandardCount_catalan_div]
      decide
    rw [eval_one_orderPolytopeHStarPoly_dual_youngCells, hc]
    norm_num
  · rw [multinomial_singleCol 4]
    decide

/-- Non-degenerate negative witnesses separating interior cells from corners and distinguishing
single-row from single-column row multiplicities and tabloid multinomials. -/
theorem cornerPolytopeBridge_negative_witness :
    ¬ YoungDiagram.IsCorner (YoungDiagram.rectangle 2 2) (0, 0) ∧
      (YoungDiagram.rectangle 1 3).rowMult 1 ≠ (YoungDiagram.rectangle 3 1).rowMult 1 ∧
      Nat.multinomial (Finset.range ((YoungDiagram.rectangle 1 3).colLen 0))
        (YoungDiagram.rectangle 1 3).rowLen ≠
      Nat.multinomial (Finset.range ((YoungDiagram.rectangle 3 1).colLen 0))
        (YoungDiagram.rectangle 3 1).rowLen := by
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    have hmem : (0, 0) ∈ YoungDiagram.corners (YoungDiagram.rectangle 2 2) :=
      YoungDiagram.mem_corners.mpr hc
    rw [corners_rectangle_succ_succ 1 1, Finset.mem_singleton] at hmem
    cases hmem
  · rw [rowMult_rectangle_one, rowMult_rectangle_col_one]
    decide
  · rw [multinomial_singleRow, multinomial_singleCol]
    decide

end Combinatorics.YoungTableauPPartInterop

end
