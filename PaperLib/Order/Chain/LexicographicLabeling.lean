module

public import PaperLib.Order.Chain.ChainDescentSet

import Mathlib.Data.List.Chain
import Mathlib.Order.LatticeIntervals

/-!
# EL- and CL-Labelings of Partially Ordered Sets

This module defines edge-lexicographic labelings (`IsELLabeling`) and chain-edge lexicographic
labelings (`IsCLLabeling`) of partially ordered sets, proves unique ascending chain existence on
intervals, establishes interval restriction invariance, derives structural prefix and descent-subset
lexicographic comparison lemmas for CL-labelings, and provides positive and negative EL-labeling
witnesses on the diamond lattice `Finset (Fin 2)` under standard Lean axioms.

## Main declarations

- `Order.IsELLabeling`, `Order.IsCLLabeling`, `Order.IsELLabeling.isCLLabeling`: definitions and
  the implication from EL-labelings to CL-labelings.
- `Order.IsCLLabeling.existsUnique_ascending`, `Order.IsELLabeling.existsUnique_ascending`:
  unique ascending saturated chains on closed intervals.
- `Order.EdgeLabeling.restrict`, `Order.ChainEdgeLabeling.restrict`,
  `Order.IsELLabeling.restrict`, `Order.IsCLLabeling.restrict`: interval restrictions and
  preservation of EL- and CL-labelings.
- `Order.not_prefix_rootedLabelSeq_of_isAscendingLabels`,
  `Order.lexLabelLt_of_rootedDescentList_subset`: prefix-avoidance and descent-inclusion
  lexicographic comparison for CL-labelings.
- `Order.bool2StandardEdgeLabeling_isELLabeling`, `Order.not_isELLabeling_const_zero_bool2`:
  positive and negative EL-labeling witnesses on `Finset (Fin 2)`.
-/

public section

namespace Order

/-! ### EL-Labelings, CL-Labelings, and Interval Restrictions -/

section ELAndCL

variable {P Λ : Type*} [PartialOrder P] [PartialOrder Λ]

/-- An edge labeling `lam : EdgeLabeling P Λ` is an EL-labeling if every nontrivial closed
interval `[x, y]` (`x < y`) has a unique ascending saturated chain, and this chain is strictly
lexicographically smaller than every other saturated chain from `x` to `y`. -/
@[expose] def IsELLabeling (lam : EdgeLabeling P Λ) : Prop :=
  ∀ ⦃x y : P⦄, x < y →
    ∃ c : List P, IsSaturatedChain x y c ∧ IsAscendingLabels (lam.labelSeq c) ∧
      ∀ c' : List P, IsSaturatedChain x y c' → c' ≠ c →
        (IsAscendingLabels (lam.labelSeq c') → False) ∧
        LexLabelLt (lam.labelSeq c) (lam.labelSeq c')

theorem isELLabeling_def (lam : EdgeLabeling P Λ) :
    IsELLabeling lam ↔
      ∀ ⦃x y : P⦄, x < y →
        ∃ c : List P, IsSaturatedChain x y c ∧ IsAscendingLabels (lam.labelSeq c) ∧
          ∀ c' : List P, IsSaturatedChain x y c' → c' ≠ c →
            (IsAscendingLabels (lam.labelSeq c') → False) ∧
            LexLabelLt (lam.labelSeq c) (lam.labelSeq c') := Iff.rfl

theorem isELLabeling_iff {lam : EdgeLabeling P Λ} :
    IsELLabeling lam ↔
      ∀ x y : P, x < y →
        ∃ c : List P, IsSaturatedChain x y c ∧ IsAscendingLabels (lam.labelSeq c) ∧
          ∀ c' : List P, IsSaturatedChain x y c' → c' ≠ c →
            (IsAscendingLabels (lam.labelSeq c') → False) ∧
            LexLabelLt (lam.labelSeq c) (lam.labelSeq c') := Iff.rfl

/-- A chain-edge labeling `lam : ChainEdgeLabeling P Λ` is a CL-labeling if for every nontrivial
closed interval `[x, y]` (`x < y`) and every root `r` from `⊥` to `x`, there is a unique
ascending saturated chain from `x` to `y` with respect to `r`, and it is strictly lexicographically
smaller than every other saturated chain from `x` to `y`. -/
@[expose] def IsCLLabeling [BoundedOrder P] (lam : ChainEdgeLabeling P Λ) : Prop :=
  ∀ ⦃x y : P⦄, x < y → ∀ r : List P, IsSaturatedChain (⊥ : P) x r →
    ∃ c : List P, IsSaturatedChain x y c ∧ IsAscendingLabels (lam.rootedLabelSeq r c) ∧
      ∀ c' : List P, IsSaturatedChain x y c' → c' ≠ c →
        (IsAscendingLabels (lam.rootedLabelSeq r c') → False) ∧
        LexLabelLt (lam.rootedLabelSeq r c) (lam.rootedLabelSeq r c')

theorem isCLLabeling_def [BoundedOrder P] (lam : ChainEdgeLabeling P Λ) :
    IsCLLabeling lam ↔
      ∀ ⦃x y : P⦄, x < y → ∀ r : List P, IsSaturatedChain (⊥ : P) x r →
        ∃ c : List P, IsSaturatedChain x y c ∧ IsAscendingLabels (lam.rootedLabelSeq r c) ∧
          ∀ c' : List P, IsSaturatedChain x y c' → c' ≠ c →
            (IsAscendingLabels (lam.rootedLabelSeq r c') → False) ∧
            LexLabelLt (lam.rootedLabelSeq r c) (lam.rootedLabelSeq r c') := Iff.rfl

theorem isCLLabeling_iff [BoundedOrder P] {lam : ChainEdgeLabeling P Λ} :
    IsCLLabeling lam ↔
      ∀ x y : P, x < y → ∀ r : List P, IsSaturatedChain (⊥ : P) x r →
        ∃ c : List P, IsSaturatedChain x y c ∧ IsAscendingLabels (lam.rootedLabelSeq r c) ∧
          ∀ c' : List P, IsSaturatedChain x y c' → c' ≠ c →
            (IsAscendingLabels (lam.rootedLabelSeq r c') → False) ∧
            LexLabelLt (lam.rootedLabelSeq r c) (lam.rootedLabelSeq r c') := Iff.rfl

/-- Every EL-labeling induces a CL-labeling via `EdgeLabeling.toChainEdgeLabeling`. -/
theorem IsELLabeling.isCLLabeling [BoundedOrder P] {lam : EdgeLabeling P Λ}
    (hlam : IsELLabeling lam) :
    IsCLLabeling lam.toChainEdgeLabeling := by
  intro x y hxy r hr
  obtain ⟨c, hc, hasc, huniq⟩ := hlam hxy
  refine ⟨c, hc, ?_, fun c' hc' hne ↦ ?_⟩
  · rwa [lam.toChainEdgeLabeling_rootedLabelSeq hr hc]
  · rw [lam.toChainEdgeLabeling_rootedLabelSeq hr hc', lam.toChainEdgeLabeling_rootedLabelSeq hr hc]
    exact huniq c' hc' hne

omit [PartialOrder Λ] in
/-- A list `c` is a saturated covering chain from `x` to `x` if and only if `c = [x]`. -/
theorem isSaturatedChain_self_iff {x : P} {c : List P} :
    IsSaturatedChain x x c ↔ c = [x] := by
  constructor
  · intro hc
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | cons u us =>
      obtain rfl : u = x := Option.some.inj hc.2.1
      cases us with
      | nil => rfl
      | cons v vs =>
        obtain ⟨huv, hvu⟩ := isSaturatedChain_cons_cons.mp hc
        exact False.elim (lt_irrefl u (lt_of_lt_of_le huv.lt hvu.le))
  · rintro rfl; exact isSaturatedChain_singleton.mpr rfl

/-- On any rooted closed interval `[x, y]` (`x ≤ y`) in a CL-poset, there exists a unique
ascending saturated chain from `x` to `y` (which equals `[x]` when `x = y`). -/
theorem IsCLLabeling.existsUnique_ascending [BoundedOrder P]
    {lam : ChainEdgeLabeling P Λ} (hlam : IsCLLabeling lam)
    {x y : P} (hxy : x ≤ y) {r : List P} (hr : IsSaturatedChain (⊥ : P) x r) :
    ∃! c : List P, IsSaturatedChain x y c ∧ IsAscendingLabels (lam.rootedLabelSeq r c) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact ⟨[x], ⟨isSaturatedChain_singleton.mpr rfl, by simp⟩,
      fun c ⟨hc, _⟩ ↦ isSaturatedChain_self_iff.mp hc⟩
  · obtain ⟨c, hc, hasc, huniq⟩ := hlam hlt r hr
    exact ⟨c, ⟨hc, hasc⟩, fun c' ⟨hc', hasc'⟩ ↦ by_contra fun hne ↦ (huniq c' hc' hne).1 hasc'⟩

/-- On any closed interval `[x, y]` (`x ≤ y`) in an EL-poset, there exists a unique ascending
saturated chain from `x` to `y` (which equals `[x]` when `x = y`). -/
theorem IsELLabeling.existsUnique_ascending {lam : EdgeLabeling P Λ} (hlam : IsELLabeling lam)
    {x y : P} (hxy : x ≤ y) :
    ∃! c : List P, IsSaturatedChain x y c ∧ IsAscendingLabels (lam.labelSeq c) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact ⟨[x], ⟨isSaturatedChain_singleton.mpr rfl, by simp⟩,
      fun c ⟨hc, _⟩ ↦ isSaturatedChain_self_iff.mp hc⟩
  · obtain ⟨c, hc, hasc, huniq⟩ := hlam hlt
    exact ⟨c, ⟨hc, hasc⟩, fun c' ⟨hc', hasc'⟩ ↦ by_contra fun hne ↦ (huniq c' hc' hne).1 hasc'⟩

omit [PartialOrder Λ] in
/-- Covering relations in a closed interval `Set.Icc x y` coincide with covering relations in
`P`. -/
theorem covBy_Icc_iff {x y : P} {a b : Set.Icc x y} :
    a ⋖ b ↔ (a : P) ⋖ (b : P) := by
  constructor
  · intro hab
    refine ⟨hab.lt, fun w haw hwb ↦ ?_⟩
    have hwIcc : w ∈ Set.Icc x y := ⟨a.2.1.trans haw.le, hwb.le.trans b.2.2⟩
    exact hab.2 (show a < ⟨w, hwIcc⟩ from haw) (show ⟨w, hwIcc⟩ < b from hwb)
  · intro hab; exact ⟨hab.lt, fun w haw hwb ↦ hab.2 haw hwb⟩

omit [PartialOrder Λ] in
/-- A chain `c` in `Set.Icc x y` is saturated from `a` to `b` iff `c.map Subtype.val` is saturated
from `(a : P)` to `(b : P)`. -/
theorem isSaturatedChain_Icc_iff {x y : P} {a b : Set.Icc x y} {c : List (Set.Icc x y)} :
    IsSaturatedChain a b c ↔ IsSaturatedChain (a : P) (b : P) (c.map Subtype.val) := by
  induction c generalizing a with
  | nil => simp [isSaturatedChain_def]
  | cons u us ih =>
    cases us with
    | nil => simp [isSaturatedChain_def, Subtype.ext_iff]
    | cons v vs =>
      constructor
      · intro hc
        obtain rfl : u = a := Option.some.inj hc.2.1
        obtain ⟨huv, hvb⟩ := isSaturatedChain_cons_cons.mp hc
        exact isSaturatedChain_cons_cons.mpr ⟨covBy_Icc_iff.mp huv, ih.mp hvb⟩
      · intro hcP
        obtain rfl : u = a := Subtype.ext (Option.some.inj hcP.2.1)
        obtain ⟨huv, hvb⟩ := isSaturatedChain_cons_cons.mp hcP
        exact isSaturatedChain_cons_cons.mpr ⟨covBy_Icc_iff.mpr huv, ih.mpr hvb⟩

omit [PartialOrder Λ] in
/-- Mapping a saturated chain in `Set.Icc x y` to `P` via `Subtype.val` preserves saturation. -/
theorem isSaturatedChain_Icc_map {x y : P} {a b : Set.Icc x y} {c : List (Set.Icc x y)}
    (hc : IsSaturatedChain a b c) :
    IsSaturatedChain (a : P) (b : P) (c.map Subtype.val) :=
  isSaturatedChain_Icc_iff.mp hc

omit [PartialOrder Λ] in
/-- Every saturated chain in `P` between endpoints of `Set.Icc x y` lifts to a saturated chain in
`Set.Icc x y`. -/
theorem exists_lift_Icc_of_isSaturatedChain {x y : P} {a b : Set.Icc x y}
    {cP : List P} (hcP : IsSaturatedChain (a : P) (b : P) cP) :
    ∃ c : List (Set.Icc x y), c.map Subtype.val = cP ∧ IsSaturatedChain a b c := by
  have hmem : ∀ z ∈ cP, z ∈ Set.Icc x y := fun z hz ↦
    ⟨a.2.1.trans (hcP.mem_Icc z hz).1, (hcP.mem_Icc z hz).2.trans b.2.2⟩
  induction cP generalizing a with
  | nil => exact (hcP.ne_nil rfl).elim
  | cons u us ih =>
    have hua : u = a.1 := Option.some.inj hcP.2.1
    subst hua
    cases us with
    | nil =>
      obtain rfl : a = b := Subtype.ext (isSaturatedChain_singleton.mp hcP)
      exact ⟨[a], rfl, isSaturatedChain_singleton.mpr rfl⟩
    | cons v vs =>
      obtain ⟨huv, hvb⟩ := isSaturatedChain_cons_cons.mp hcP
      let v' : Set.Icc x y := ⟨v, hmem v (by simp)⟩
      obtain ⟨c', hmap', hc'⟩ := ih (a := v') hvb fun z hz ↦ hmem z (List.mem_cons_of_mem a.1 hz)
      refine ⟨a :: c', by simp [hmap'], ?_⟩
      cases c' with
      | nil => exact (hc'.ne_nil rfl).elim
      | cons w ws =>
        obtain rfl : w = v' := Option.some.inj hc'.2.1
        exact isSaturatedChain_cons_cons.mpr ⟨covBy_Icc_iff.mpr huv, hc'⟩

/-- Restriction of an edge labeling `lam` on `P` to any closed interval `Set.Icc x y`. -/
@[expose] def EdgeLabeling.restrict (lam : EdgeLabeling P Λ) (x y : P) :
    EdgeLabeling (Set.Icc x y) Λ :=
  fun e ↦ lam ⟨(e.1.1.1, e.1.2.1), covBy_Icc_iff.mp e.2⟩

omit [PartialOrder Λ] in
theorem EdgeLabeling.restrict_def (lam : EdgeLabeling P Λ) (x y : P) :
    lam.restrict x y = fun e ↦ lam ⟨(e.1.1.1, e.1.2.1), covBy_Icc_iff.mp e.2⟩ := rfl

omit [PartialOrder Λ] in
@[simp]
theorem EdgeLabeling.restrict_apply (lam : EdgeLabeling P Λ) (x y : P)
    (e : CovByEdge (Set.Icc x y)) :
    lam.restrict x y e = lam ⟨(e.1.1.1, e.1.2.1), covBy_Icc_iff.mp e.2⟩ := rfl

omit [PartialOrder Λ] in
/-- The label sequence of a saturated chain `c` in `Set.Icc x y` under `lam.restrict x y` agrees
with the label sequence of `c.map Subtype.val` under `lam`. -/
theorem EdgeLabeling.restrict_labelSeq (lam : EdgeLabeling P Λ) (x y : P)
    {a b : Set.Icc x y} {c : List (Set.Icc x y)} (hc : IsSaturatedChain a b c) :
    (lam.restrict x y).labelSeq c = lam.labelSeq (c.map Subtype.val) := by
  induction c generalizing a with
  | nil => exact (hc.ne_nil rfl).elim
  | cons u us ih =>
    obtain rfl : u = a := Option.some.inj hc.2.1
    cases us with
    | nil => simp
    | cons v vs =>
      obtain ⟨huv, hvb⟩ := isSaturatedChain_cons_cons.mp hc
      rw [List.map_cons, List.map_cons, (lam.restrict x y).labelSeq_cons_cons vs huv,
        lam.labelSeq_cons_cons (vs.map Subtype.val) (covBy_Icc_iff.mp huv), ih hvb]
      rfl

/-- Restricting an EL-labeling to any closed interval `Set.Icc x y` preserves `IsELLabeling`. -/
theorem IsELLabeling.restrict {lam : EdgeLabeling P Λ} (hlam : IsELLabeling lam) (x y : P) :
    IsELLabeling (lam.restrict x y) := by
  intro u v huv
  obtain ⟨cP, hcP, hascP, huniq⟩ := hlam (show (u : P) < (v : P) from huv)
  obtain ⟨c, hmap, hc⟩ := exists_lift_Icc_of_isSaturatedChain hcP
  refine ⟨c, hc, ?_, fun c' hc' hne ↦ ?_⟩
  · rw [lam.restrict_labelSeq x y hc, hmap]; exact hascP
  · have hmap_ne : c'.map Subtype.val ≠ cP := fun heq ↦
      hne ((List.map_injective_iff.mpr Subtype.coe_injective) (heq.trans hmap.symm))
    rw [lam.restrict_labelSeq x y hc', lam.restrict_labelSeq x y hc, hmap]
    exact huniq (c'.map Subtype.val) (isSaturatedChain_Icc_map hc') hmap_ne

omit [PartialOrder Λ] in
/-- Lifting a rooted prefix inside `Set.Icc x y` to a saturated chain from `⊥ : P` by
concatenation with a fixed root `hr : IsSaturatedChain (⊥ : P) x r`. -/
theorem restrict_root_isSaturated [BoundedOrder P] {x y : P} [Fact (x ≤ y)]
    {r : List P} (hr : IsSaturatedChain (⊥ : P) x r) (re : RootedCovByEdge (Set.Icc x y)) :
    IsSaturatedChain (⊥ : P) re.edge.1.1.1 (saturatedChainConcat r (re.root.map Subtype.val)) :=
  hr.concat (isSaturatedChain_Icc_map re.isSaturatedChain_root)

/-- Restriction of a chain-edge labeling `lam` on `P` to a closed interval `Set.Icc x y` with
respect to a saturated root `hr : IsSaturatedChain (⊥ : P) x r`. -/
@[expose] def ChainEdgeLabeling.restrict [BoundedOrder P] (lam : ChainEdgeLabeling P Λ)
    {x y : P} [Fact (x ≤ y)] {r : List P} (hr : IsSaturatedChain (⊥ : P) x r) :
    ChainEdgeLabeling (Set.Icc x y) Λ :=
  fun re ↦
    lam ⟨saturatedChainConcat r (re.root.map Subtype.val),
      ⟨(re.edge.1.1.1, re.edge.1.2.1), covBy_Icc_iff.mp re.edge.2⟩,
      restrict_root_isSaturated hr re⟩

omit [PartialOrder Λ] in
theorem ChainEdgeLabeling.restrict_def [BoundedOrder P] (lam : ChainEdgeLabeling P Λ)
    {x y : P} [Fact (x ≤ y)] {r : List P} (hr : IsSaturatedChain (⊥ : P) x r) :
    lam.restrict (y := y) hr = fun re ↦
      lam ⟨saturatedChainConcat r (re.root.map Subtype.val),
        ⟨(re.edge.1.1.1, re.edge.1.2.1), covBy_Icc_iff.mp re.edge.2⟩,
        restrict_root_isSaturated hr re⟩ := rfl

omit [PartialOrder Λ] in
@[simp]
theorem ChainEdgeLabeling.restrict_apply [BoundedOrder P] (lam : ChainEdgeLabeling P Λ)
    {x y : P} [Fact (x ≤ y)] {r : List P} (hr : IsSaturatedChain (⊥ : P) x r)
    (re : RootedCovByEdge (Set.Icc x y)) :
    lam.restrict (y := y) hr re =
      lam ⟨saturatedChainConcat r (re.root.map Subtype.val),
        ⟨(re.edge.1.1.1, re.edge.1.2.1), covBy_Icc_iff.mp re.edge.2⟩,
        restrict_root_isSaturated hr re⟩ := rfl

omit [PartialOrder Λ] in
/-- The rooted label sequence of `c` in `Set.Icc x y` under `lam.restrict (y := y) hr` agrees with
the rooted label sequence of `c.map Subtype.val` in `P` rooted at
`saturatedChainConcat r (rSub.map Subtype.val)`. -/
theorem ChainEdgeLabeling.restrict_rootedLabelSeq [BoundedOrder P]
    (lam : ChainEdgeLabeling P Λ) {x y : P} [Fact (x ≤ y)] {r : List P}
    (hr : IsSaturatedChain (⊥ : P) x r) {u v : Set.Icc x y}
    {rSub c : List (Set.Icc x y)}
    (hrSub : IsSaturatedChain (⊥ : Set.Icc x y) u rSub) (hc : IsSaturatedChain u v c) :
    (lam.restrict (y := y) hr).rootedLabelSeq rSub c =
      lam.rootedLabelSeq (saturatedChainConcat r (rSub.map Subtype.val)) (c.map Subtype.val) := by
  induction c generalizing u rSub with
  | nil => exact (hc.ne_nil rfl).elim
  | cons a l ih =>
    have hau : a = u := Option.some.inj hc.2.1
    subst a
    cases l with
    | nil => simp
    | cons b bs =>
      obtain ⟨hab, hbv⟩ := isSaturatedChain_cons_cons.mp hc
      have hrFull : IsSaturatedChain (⊥ : P) u.1 (saturatedChainConcat r (rSub.map Subtype.val)) :=
        hr.concat (isSaturatedChain_Icc_map hrSub)
      have hmap_cons : (u :: b :: bs).map Subtype.val = u.1 :: b.1 :: bs.map Subtype.val := rfl
      rw [hmap_cons, (lam.restrict (y := y) hr).rootedLabelSeq_cons_cons bs hrSub hab,
        lam.rootedLabelSeq_cons_cons (bs.map Subtype.val) hrFull (covBy_Icc_iff.mp hab)]
      congr 1
      rw [ih (saturatedChainConcat_pair_isSaturated hrSub hab) hbv]
      have hmap_concat : (saturatedChainConcat rSub [u, b]).map Subtype.val =
          saturatedChainConcat (rSub.map Subtype.val) [u.1, b.1] := by
        simp [saturatedChainConcat_def]
      have hroot :
          saturatedChainConcat (saturatedChainConcat r (rSub.map Subtype.val)) [u.1, b.1] =
            saturatedChainConcat r (saturatedChainConcat (rSub.map Subtype.val) [u.1, b.1]) :=
        saturatedChainConcat_assoc fun h ↦ hrSub.ne_nil (List.map_eq_nil_iff.mp h)
      rw [hmap_concat, ← hroot]
      rfl

/-- Restricting a CL-labeling to any rooted closed interval `(Set.Icc x y, r)` preserves
`IsCLLabeling`. -/
theorem IsCLLabeling.restrict [BoundedOrder P] {lam : ChainEdgeLabeling P Λ}
    (hlam : IsCLLabeling lam) {x y : P} [Fact (x ≤ y)] {r : List P}
    (hr : IsSaturatedChain (⊥ : P) x r) :
    IsCLLabeling (lam.restrict (y := y) hr) := by
  intro u v huv rSub hrSub
  have hrFull : IsSaturatedChain (⊥ : P) u.1 (saturatedChainConcat r (rSub.map Subtype.val)) :=
    hr.concat (isSaturatedChain_Icc_map hrSub)
  obtain ⟨cP, hcP, hascP, huniq⟩ := hlam (show (u : P) < (v : P) from huv)
    (saturatedChainConcat r (rSub.map Subtype.val)) hrFull
  obtain ⟨c, hmap, hc⟩ := exists_lift_Icc_of_isSaturatedChain hcP
  refine ⟨c, hc, ?_, fun c' hc' hne ↦ ?_⟩
  · rw [lam.restrict_rootedLabelSeq hr hrSub hc, hmap]; exact hascP
  · have hmap_ne : c'.map Subtype.val ≠ cP := fun heq ↦
      hne ((List.map_injective_iff.mpr Subtype.coe_injective) (heq.trans hmap.symm))
    rw [lam.restrict_rootedLabelSeq hr hrSub hc', lam.restrict_rootedLabelSeq hr hrSub hc, hmap]
    exact huniq (c'.map Subtype.val) (isSaturatedChain_Icc_map hc') hmap_ne

end ELAndCL

/-! ### Prefix Avoidance and Descent-Subset Lexicographic Comparison -/

section LexicographicComparison

variable {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]

omit [BoundedOrder P] [PartialOrder Λ] in
/-- Any saturated covering chain between `x` and `y` with `x ⋖ y` equals `[x, y]`. -/
theorem isSaturatedChain_covBy_eq {x y : P} {c : List P}
    (hc : IsSaturatedChain x y c) (hxy : x ⋖ y) : c = [x, y] := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons u us =>
    obtain rfl : u = x := Option.some.inj hc.2.1
    cases us with
    | nil => exact False.elim (hxy.ne (isSaturatedChain_singleton.mp hc))
    | cons v vs =>
      obtain ⟨hxv, hvy⟩ := isSaturatedChain_cons_cons.mp hc
      cases vs with
      | nil => obtain rfl : v = y := isSaturatedChain_singleton.mp hvy; rfl
      | cons w ws =>
        obtain ⟨hvw, hwy⟩ := isSaturatedChain_cons_cons.mp hvy
        exact False.elim (hxy.2 hxv.lt (hvw.lt.trans_le hwy.le))

omit [BoundedOrder P] [PartialOrder Λ] in
/-- Any saturated covering chain `c` from `x` to `z` of length at least `m` splits at step `m`
into saturated chains `c₁` from `x` to `u` (of length `m`) and `c₂` from `u` to `z`. -/
theorem exists_split_at_length_of_isSaturatedChain :
    ∀ (m : ℕ) {x z : P} {c : List P}, IsSaturatedChain x z c → m ≤ saturatedChainLength c →
      ∃ (u : P) (c₁ c₂ : List P),
        c = saturatedChainConcat c₁ c₂ ∧ IsSaturatedChain x u c₁ ∧
          IsSaturatedChain u z c₂ ∧ saturatedChainLength c₁ = m
  | 0, x, z, c, hc, _ =>
    ⟨x, [x], c, by
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | cons u us =>
        obtain rfl : u = x := Option.some.inj hc.2.1; simp [saturatedChainConcat_def],
      isSaturatedChain_singleton.mpr rfl, hc, rfl⟩
  | m + 1, x, z, c, hc, hm => by
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | cons u us =>
      obtain rfl : x = u := (Option.some.inj hc.2.1).symm
      cases us with
      | nil => simp at hm
      | cons v vs =>
        obtain ⟨hxv, hvz⟩ := isSaturatedChain_cons_cons.mp hc
        rw [saturatedChainLength_cons_cons, Nat.add_le_add_iff_right] at hm
        obtain ⟨w, c₁', c₂, hcat, hc₁', hc₂, hlen₁⟩ :=
          exists_split_at_length_of_isSaturatedChain m hvz hm
        refine ⟨w, x :: c₁', c₂, ?_, ?_, hc₂, ?_⟩
        · rw [saturatedChainConcat_cons_left, ← hcat]
        · cases c₁' with
          | nil => exact (hc₁'.ne_nil rfl).elim
          | cons q qs =>
            obtain rfl : q = v := Option.some.inj hc₁'.2.1
            exact isSaturatedChain_cons_cons.mpr ⟨hxv, hc₁'⟩
        · cases c₁' with
          | nil => exact (hc₁'.ne_nil rfl).elim
          | cons q qs => simpa [saturatedChainLength_def] using hlen₁

omit [PartialOrder P] [BoundedOrder P] in
/-- Concatenating two ascending label lists sharing a pivot label `a` yields an ascending label
list. -/
theorem isAscendingLabels_append_cons {pre : List Λ} {a : Λ} {suf : List Λ}
    (h1 : IsAscendingLabels (pre ++ [a])) (h2 : IsAscendingLabels (a :: suf)) :
    IsAscendingLabels (pre ++ a :: suf) := by
  induction pre with
  | nil => exact h2
  | cons u pre' ih =>
    cases pre' with
    | nil =>
      rw [List.singleton_append, isAscendingLabels_cons_cons] at h1
      rw [List.singleton_append, isAscendingLabels_cons_cons]
      exact ⟨h1.1, h2⟩
    | cons v pre'' =>
      rw [List.cons_append, List.cons_append, isAscendingLabels_cons_cons] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

/-- In a CL-poset, the label sequence of a unique ascending chain `c₁` from `x` to `z` cannot be
a prefix of the label sequence of any distinct saturated chain `c₂` from `x` to `z`. -/
theorem not_prefix_rootedLabelSeq_of_isAscendingLabels
    {lam : ChainEdgeLabeling P Λ} (hlam : IsCLLabeling lam)
    {x z : P} {r c₁ c₂ : List P}
    (hr : IsSaturatedChain (⊥ : P) x r)
    (hc₁ : IsSaturatedChain x z c₁) (hc₂ : IsSaturatedChain x z c₂)
    (hne : c₁ ≠ c₂) (hasc₁ : IsAscendingLabels (lam.rootedLabelSeq r c₁)) :
    ¬ ∃ tail : List Λ, lam.rootedLabelSeq r c₂ = lam.rootedLabelSeq r c₁ ++ tail := by
  rintro ⟨tail, hpre⟩
  have hxz : x < z := hc₁.le.lt_of_ne fun heq ↦ by
    subst heq
    exact hne ((isSaturatedChain_self_iff.mp hc₁).trans (isSaturatedChain_self_iff.mp hc₂).symm)
  obtain ⟨c_min, _, _, huniq⟩ := hlam hxz r hr
  obtain rfl : c₁ = c_min := by_contra fun hne' ↦ (huniq c₁ hc₁ hne').1 hasc₁
  have hlex₁₂ := (huniq c₂ hc₂ hne.symm).2
  cases tail with
  | nil => rw [List.append_nil] at hpre; exact LexLabelLt.irrefl _ (hpre ▸ hlex₁₂)
  | cons b s₂ =>
    set w₁ := lam.rootedLabelSeq r c₁
    have hk_ge : 2 ≤ w₁.length := by
      by_contra hk
      rw [lam.length_rootedLabelSeq hr hc₁] at hk
      cases c₁ with
      | nil => exact hc₁.ne_nil rfl
      | cons u us =>
        obtain rfl : u = x := Option.some.inj hc₁.2.1
        cases us with
        | nil => exact hxz.ne (isSaturatedChain_singleton.mp hc₁)
        | cons v vs =>
          cases vs with
          | nil =>
            obtain rfl : v = z :=
              isSaturatedChain_singleton.mp (isSaturatedChain_cons_cons.mp hc₁).2
            exact hne (isSaturatedChain_covBy_eq hc₂ (isSaturatedChain_cons_cons.mp hc₁).1).symm
          | cons _ _ => simp [saturatedChainLength_def] at hk
    obtain ⟨m, hm_eq⟩ : ∃ m, w₁.length = m + 1 := ⟨w₁.length - 1, by omega⟩
    have hlen₂ : saturatedChainLength c₂ = m + 2 + s₂.length := by
      rw [← lam.length_rootedLabelSeq hr hc₂, hpre, List.length_append, hm_eq]; simp; omega
    obtain ⟨u, c₂_pre, c₂_suf, hcat₂, hc₂_pre, hc₂_suf, hlen_pre⟩ :=
      exists_split_at_length_of_isSaturatedChain m hc₂ (by omega)
    have hlen_suf : saturatedChainLength c₂_suf = 2 + s₂.length := by
      have := hc₂_pre.length_concat hc₂_suf; rw [← hcat₂, hlen₂, hlen_pre] at this; omega
    have huz : u < z := hc₂_suf.le.lt_of_ne fun heq ↦ by
      subst heq; rw [isSaturatedChain_self_iff.mp hc₂_suf] at hlen_suf
      simp only [saturatedChainLength_singleton] at hlen_suf; omega
    have hnot_cov : ¬ (u ⋖ z) := fun hcov ↦ by
      rw [isSaturatedChain_covBy_eq hc₂_suf hcov] at hlen_suf
      simp only [saturatedChainLength_cons_cons, saturatedChainLength_singleton] at hlen_suf
      omega
    let r_u := saturatedChainConcat r c₂_pre
    have hr_u : IsSaturatedChain (⊥ : P) u r_u := hr.concat hc₂_pre
    have hw₁_split : w₁ = w₁.take m ++ [w₁[m]'(by omega)] := by
      rw [← List.take_succ_eq_append_getElem (by omega), ← hm_eq, List.take_length]
    have hconcat_eq : w₁.take m ++ (w₁[m]'(by omega) :: b :: s₂) =
        lam.rootedLabelSeq r c₂_pre ++ lam.rootedLabelSeq r_u c₂_suf := by
      rw [← lam.rootedLabelSeq_concat hr hc₂_pre hc₂_suf, ← hcat₂, hpre]
      conv_rhs => rw [hw₁_split]
      rw [List.append_assoc, List.singleton_append]
    have htake_len : (w₁.take m).length = (lam.rootedLabelSeq r c₂_pre).length := by
      rw [List.length_take_of_le (by omega), lam.length_rootedLabelSeq hr hc₂_pre, hlen_pre]
    obtain ⟨htake_eq, hsuf_eq⟩ := List.append_inj hconcat_eq htake_len
    obtain ⟨c_star, hc_star, hasc_star, huniq_star⟩ := hlam huz r_u hr_u
    have hstar_len : 1 ≤ (lam.rootedLabelSeq r_u c_star).length := by
      rw [lam.length_rootedLabelSeq hr_u hc_star]
      cases c_star with
      | nil => exact (hc_star.ne_nil rfl).elim
      | cons a l =>
        obtain rfl : a = u := Option.some.inj hc_star.2.1
        cases l with
        | nil => exact False.elim (huz.ne (isSaturatedChain_singleton.mp hc_star))
        | cons _ _ => simp
    cases hstar_w : lam.rootedLabelSeq r_u c_star with
    | nil => simp [hstar_w] at hstar_len
    | cons α tail_star =>
      have hα_le : α < w₁[m]'(by omega) ∨ α = w₁[m]'(by omega) := by
        by_cases hcs : c_star = c₂_suf
        · subst hcs; rw [← hsuf_eq] at hstar_w; injection hstar_w with hα; exact Or.inr hα.symm
        · have hlex_star := (huniq_star c₂_suf hc₂_suf (Ne.symm hcs)).2
          rw [hstar_w, ← hsuf_eq, lexLabelLt_cons_cons] at hlex_star
          exact hlex_star.elim Or.inl (fun ⟨heq, _⟩ ↦ Or.inr heq)
      let c' := saturatedChainConcat c₂_pre c_star
      have hc' : IsSaturatedChain x z c' := hc₂_pre.concat hc_star
      have hw' : lam.rootedLabelSeq r c' = w₁.take m ++ (α :: tail_star) := by
        rw [lam.rootedLabelSeq_concat hr hc₂_pre hc_star, ← htake_eq, hstar_w]
      rcases hα_le with hα_lt | hα_eq
      · have hlex_back : LexLabelLt (lam.rootedLabelSeq r c') w₁ := by
          rw [hw']
          conv_rhs => rw [hw₁_split]
          exact LexLabelLt.append_left (w₁.take m) (LexLabelLt.head_lt tail_star [] hα_lt)
        have hc'_ne : c' ≠ c₁ := fun heq ↦ by
          rw [heq] at hlex_back; exact LexLabelLt.irrefl w₁ hlex_back
        exact LexLabelLt.asymm (huniq c' hc' hc'_ne).2 hlex_back
      · have hasc' : IsAscendingLabels (lam.rootedLabelSeq r c') := by
          rw [hw', hα_eq]
          refine isAscendingLabels_append_cons (hw₁_split ▸ hasc₁) ?_
          rw [← hα_eq, ← hstar_w]; exact hasc_star
        have hc'_ne : c' ≠ c₁ := by
          intro heq
          have hlen_c' : saturatedChainLength c' =
              saturatedChainLength c₂_pre + saturatedChainLength c_star :=
            hc₂_pre.length_concat hc_star
          rw [heq, ← lam.length_rootedLabelSeq hr hc₁, hm_eq, hlen_pre] at hlen_c'
          have hstar_1 : saturatedChainLength c_star = 1 := by omega
          cases c_star with
          | nil => exact hc_star.ne_nil rfl
          | cons a l =>
            obtain rfl : a = u := Option.some.inj hc_star.2.1
            cases l with
            | nil => simp at hstar_1
            | cons b' bs =>
              cases bs with
              | nil =>
                obtain ⟨hub', hb'z⟩ := isSaturatedChain_cons_cons.mp hc_star
                obtain rfl : b' = z := isSaturatedChain_singleton.mp hb'z
                exact hnot_cov hub'
              | cons _ _ => simp at hstar_1
        exact (huniq c' hc' hc'_ne).1 hasc'

omit [BoundedOrder P] [PartialOrder Λ] in
private lemma isSaturatedChain_second_eq_of_mem {x z u w : P} {ws : List P}
    (hc : IsSaturatedChain x z (x :: w :: ws)) (hxu : x ⋖ u) (hu : u ∈ x :: w :: ws) :
    w = u := by
  obtain ⟨hxw, hwz⟩ := isSaturatedChain_cons_cons.mp hc
  rcases List.mem_cons.mp hu with rfl | hu'
  · exact False.elim (hxu.ne rfl)
  · rcases List.mem_cons.mp hu' with rfl | hu''
    · rfl
    · exact False.elim (hxu.2 hxw.lt ((List.pairwise_cons.mp
        (List.isChain_iff_pairwise.mp hwz.strictMono)).1 u hu''))

/-- In a CL-poset, if every rooted descent vertex of `c₁` belongs to a distinct saturated chain
`c₂` with the same endpoints, then `c₁` precedes `c₂` strictly in lexicographic label order. -/
theorem lexLabelLt_of_rootedDescentList_subset
    {lam : ChainEdgeLabeling P Λ} (hlam : IsCLLabeling lam)
    {x y : P} {r c₁ c₂ : List P}
    (hr : IsSaturatedChain (⊥ : P) x r)
    (hc₁ : IsSaturatedChain x y c₁) (hc₂ : IsSaturatedChain x y c₂)
    (hne : c₁ ≠ c₂) (hsub : ∀ w ∈ lam.rootedDescentList r c₁, w ∈ c₂) :
    LexLabelLt (lam.rootedLabelSeq r c₁) (lam.rootedLabelSeq r c₂) := by
  induction c₁ generalizing x r c₂ with
  | nil => exact (hc₁.ne_nil rfl).elim
  | cons a l ih =>
    obtain rfl : x = a := (Option.some.inj hc₁.2.1).symm
    cases l with
    | nil =>
      obtain rfl : x = y := isSaturatedChain_singleton.mp hc₁
      exact False.elim (hne (isSaturatedChain_self_iff.mp hc₂).symm)
    | cons u₁ l' =>
      obtain ⟨hxu₁, hu₁y⟩ := isSaturatedChain_cons_cons.mp hc₁
      cases l' with
      | nil =>
        obtain rfl : u₁ = y := isSaturatedChain_singleton.mp hu₁y
        exact False.elim (hne (isSaturatedChain_covBy_eq hc₂ hxu₁).symm)
      | cons v₁ rest₁ =>
        obtain ⟨hu₁v₁, hv₁y⟩ := isSaturatedChain_cons_cons.mp hu₁y
        have hxy_lt : x < y := hxu₁.lt.trans (hu₁v₁.lt.trans_le hv₁y.le)
        cases hc₂_eq : c₂ with
        | nil => exact (hc₂.ne_nil hc₂_eq).elim
        | cons a₂ l₂ =>
          subst hc₂_eq
          obtain rfl : x = a₂ := (Option.some.inj hc₂.2.1).symm
          cases l₂ with
          | nil => exact False.elim (hxy_lt.ne (isSaturatedChain_singleton.mp hc₂))
          | cons u₂ rest₂ =>
            obtain ⟨hxu₂, hu₂y⟩ := isSaturatedChain_cons_cons.mp hc₂
            by_cases hu_eq : u₁ = u₂
            · subst hu_eq
              have hne' : u₁ :: v₁ :: rest₁ ≠ u₁ :: rest₂ := fun h ↦ hne (congrArg (x :: ·) h)
              have hr' := saturatedChainConcat_pair_isSaturated hr hxu₁
              have hsub' : ∀ w ∈ lam.rootedDescentList (saturatedChainConcat r [x, u₁])
                  (u₁ :: v₁ :: rest₁), w ∈ u₁ :: rest₂ := by
                intro w hw
                have hw₁ : w ∈ lam.rootedDescentList r (x :: u₁ :: v₁ :: rest₁) := by
                  rw [lam.rootedDescentList_cons_cons_cons rest₁ hr hxu₁ hu₁v₁]
                  by_cases hdesc : ¬ lam ⟨r, ⟨(x, u₁), hxu₁⟩, hr⟩ ≤
                      lam ⟨saturatedChainConcat r [x, u₁], ⟨(u₁, v₁), hu₁v₁⟩, hr'⟩
                  · rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hdesc)]
                    exact List.mem_cons_of_mem u₁ hw
                  · rw [@ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _
                      (eq_false hdesc)]
                    exact hw
                rcases List.mem_cons.mp (hsub w hw₁) with rfl | hw₂'
                · exact False.elim (hxu₁.lt.asymm (lam.mem_rootedDescentList_lt hu₁y hw).1)
                · exact hw₂'
              rw [lam.rootedLabelSeq_cons_cons (v₁ :: rest₁) hr hxu₁,
                lam.rootedLabelSeq_cons_cons rest₂ hr hxu₁]
              exact LexLabelLt.tail_lt _ (ih hr' hu₁y hu₂y hne' hsub')
            · cases hdl : lam.rootedDescentList r (x :: u₁ :: v₁ :: rest₁) with
              | nil =>
                have hasc₁ := lam.isAscendingLabels_of_rootedDescentList_eq_nil hr hc₁ hdl
                obtain ⟨c_min, _, _, huniq⟩ := hlam hxy_lt r hr
                have hc₁_eq : x :: u₁ :: v₁ :: rest₁ = c_min :=
                  by_contra fun hne' ↦ (huniq _ hc₁ hne').1 hasc₁
                rw [hc₁_eq]
                exact (huniq _ hc₂ (hc₁_eq ▸ hne.symm)).2
              | cons z restDesc =>
                obtain ⟨hz_mem₁, hasc_init₁⟩ :=
                  lam.isAscendingLabels_init_of_rootedDescentList_cons hr hc₁ hdl
                obtain ⟨hxz_lt, _, _⟩ :=
                  lam.mem_rootedDescentList_lt hc₁ (hdl ▸ List.mem_cons_self)
                have hz_mem₂ : z ∈ x :: u₂ :: rest₂ := hsub z (hdl ▸ List.mem_cons_self)
                have hu₁z_le : u₁ ≤ z := by
                  rcases List.mem_cons.mp hz_mem₁ with rfl | hz'
                  · exact False.elim (lt_irrefl _ hxz_lt)
                  · rcases List.mem_cons.mp hz' with rfl | hz''
                    · exact le_rfl
                    · exact ((List.pairwise_cons.mp
                        (List.isChain_iff_pairwise.mp hu₁y.strictMono)).1 z hz'').le
                let c₁_init := saturatedChainInit (x :: u₁ :: v₁ :: rest₁) z
                let c₁_tail := saturatedChainTail (x :: u₁ :: v₁ :: rest₁) z
                let c₂_init := saturatedChainInit (x :: u₂ :: rest₂) z
                let c₂_tail := saturatedChainTail (x :: u₂ :: rest₂) z
                have hc₁_init : IsSaturatedChain x z c₁_init := hc₁.init hz_mem₁
                have hc₁_tail : IsSaturatedChain z y c₁_tail := hc₁.tail hz_mem₁
                have hc₂_init : IsSaturatedChain x z c₂_init := hc₂.init hz_mem₂
                have hc₂_tail : IsSaturatedChain z y c₂_tail := hc₂.tail hz_mem₂
                have hinit_ne : c₁_init ≠ c₂_init := by
                  intro heq
                  have hu₁_in : u₁ ∈ c₂_init := heq ▸ mem_saturatedChainInit.mpr ⟨by simp, hu₁z_le⟩
                  cases hc₂_eq' : c₂_init with
                  | nil => exact hc₂_init.ne_nil hc₂_eq'
                  | cons a' l' =>
                    cases l' with
                    | nil =>
                      rw [hc₂_eq'] at hc₂_init
                      obtain rfl : a' = x := Option.some.inj hc₂_init.2.1
                      exact hxz_lt.ne (isSaturatedChain_singleton.mp hc₂_init)
                    | cons w ws =>
                      have hax : a' = x := by
                        have hh := hc₂_init.2.1; rw [hc₂_eq'] at hh; exact Option.some.inj hh
                      have hc₂_init' : IsSaturatedChain x z (x :: w :: ws) := by
                        simpa [hc₂_eq', hax] using hc₂_init
                      have hw_mem : w ∈ x :: u₂ :: rest₂ :=
                        (mem_saturatedChainInit.mp
                          (by rw [hc₂_eq']; simp : w ∈ c₂_init)).1
                      have hwu₂ : u₂ = w := isSaturatedChain_second_eq_of_mem hc₂
                        (isSaturatedChain_cons_cons.mp hc₂_init').1 hw_mem
                      have hwu₁ : w = u₁ := isSaturatedChain_second_eq_of_mem hc₂_init' hxu₁
                        (by rw [hc₂_eq'] at hu₁_in; simpa [hax] using hu₁_in)
                      exact hu_eq (hwu₁.symm.trans hwu₂.symm)
                obtain ⟨c_min, _, _, huniq⟩ := hlam hxz_lt r hr
                have hc₁_init_eq : c₁_init = c_min :=
                  by_contra fun hne' ↦ (huniq c₁_init hc₁_init hne').1 hasc_init₁
                have hlex_init : LexLabelLt (lam.rootedLabelSeq r c₁_init)
                    (lam.rootedLabelSeq r c₂_init) :=
                  hc₁_init_eq ▸ (huniq c₂_init hc₂_init (hc₁_init_eq ▸ hinit_ne.symm)).2
                have hnot_pre := not_prefix_rootedLabelSeq_of_isAscendingLabels
                  hlam hr hc₁_init hc₂_init hinit_ne hasc_init₁
                have hlex_full := hlex_init.append_of_not_prefix hnot_pre
                  (lam.rootedLabelSeq (saturatedChainConcat r c₁_init) c₁_tail)
                  (lam.rootedLabelSeq (saturatedChainConcat r c₂_init) c₂_tail)
                rw [← lam.rootedLabelSeq_concat hr hc₁_init hc₁_tail,
                  hc₁.concat_init_tail hz_mem₁,
                  ← lam.rootedLabelSeq_concat hr hc₂_init hc₂_tail,
                  hc₂.concat_init_tail hz_mem₂] at hlex_full
                exact hlex_full

end LexicographicComparison

/-! ### Diamond-Lattice EL-Labeling Witnesses -/

section DiamondWitness

private lemma exists_unique_ascending_of_covBy {P Λ : Type*} [PartialOrder P] [PartialOrder Λ]
    (lam : EdgeLabeling P Λ) {x y : P} (hxy : x ⋖ y) :
    ∃ c : List P, IsSaturatedChain x y c ∧ IsAscendingLabels (lam.labelSeq c) ∧
      ∀ c' : List P, IsSaturatedChain x y c' → c' ≠ c →
        (IsAscendingLabels (lam.labelSeq c') → False) ∧
        LexLabelLt (lam.labelSeq c) (lam.labelSeq c') :=
  ⟨[x, y], isSaturatedChain_cons_cons.mpr ⟨hxy, isSaturatedChain_singleton.mpr rfl⟩,
    by rw [lam.labelSeq_cons_cons [] hxy]; exact isAscendingLabels_singleton _,
    fun c' hc' hne ↦ False.elim (hne (isSaturatedChain_covBy_eq hc' hxy))⟩

/-- Concrete positive witness on the diamond lattice `Finset (Fin 2)` under standard Lean axioms:
`bool2StandardEdgeLabeling` is an EL-labeling. -/
theorem bool2StandardEdgeLabeling_isELLabeling :
    IsELLabeling bool2StandardEdgeLabeling := by
  intro x y hxy
  have hcases : (x = ∅ ∧ y = {0}) ∨ (x = ∅ ∧ y = {1}) ∨
      (x = {0} ∧ y = {0, 1}) ∨ (x = {1} ∧ y = {0, 1}) ∨ (x = ∅ ∧ y = {0, 1}) := by
    revert x y hxy; decide
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact exists_unique_ascending_of_covBy _ bool2_cov0
  · exact exists_unique_ascending_of_covBy _ bool2_cov1
  · exact exists_unique_ascending_of_covBy _ bool2_cov01
  · exact exists_unique_ascending_of_covBy _ bool2_cov10
  · let c₀ : List (Finset (Fin 2)) := [∅, {0}, {0, 1}]
    let c₁ : List (Finset (Fin 2)) := [∅, {1}, {0, 1}]
    have hc₀ : IsSaturatedChain (∅ : Finset (Fin 2)) {0, 1} c₀ :=
      isSaturatedChain_cons_cons.mpr
        ⟨bool2_cov0, isSaturatedChain_cons_cons.mpr ⟨bool2_cov01,
          isSaturatedChain_singleton.mpr rfl⟩⟩
    have hw₀ : bool2StandardEdgeLabeling.labelSeq c₀ = [(0 : Fin 2), 1] := by
      rw [bool2StandardEdgeLabeling.labelSeq_cons_cons [{0, 1}] bool2_cov0,
        bool2StandardEdgeLabeling.labelSeq_cons_cons [] bool2_cov01]
      rfl
    have hw₁ : bool2StandardEdgeLabeling.labelSeq c₁ = [(1 : Fin 2), 0] := by
      rw [bool2StandardEdgeLabeling.labelSeq_cons_cons [{0, 1}] bool2_cov1,
        bool2StandardEdgeLabeling.labelSeq_cons_cons [] bool2_cov10]
      rfl
    refine ⟨c₀, hc₀, ?_, fun c' hc' hne ↦ ?_⟩
    · rw [hw₀, isAscendingLabels_cons_cons]
      exact ⟨by decide, isAscendingLabels_singleton 1⟩
    · rcases bool2_chain_empty_univ hc' with rfl | rfl
      · exact (hne rfl).elim
      · change ¬ IsAscendingLabels (bool2StandardEdgeLabeling.labelSeq c₁) ∧
          LexLabelLt (bool2StandardEdgeLabeling.labelSeq c₀)
            (bool2StandardEdgeLabeling.labelSeq c₁)
        rw [hw₀, hw₁, isAscendingLabels_cons_cons, lexLabelLt_cons_cons]
        exact ⟨fun ⟨h10, _⟩ ↦ absurd h10 (by decide), Or.inl (by decide)⟩

/-- Concrete negative witness on `Finset (Fin 2)` under standard Lean axioms: the constant zero
edge labeling is not an EL-labeling, since both `[∅, {0}, {0, 1}]` and `[∅, {1}, {0, 1}]` have
ascending label sequence `[0, 0]`, violating uniqueness on `[∅, {0, 1}]`. -/
theorem not_isELLabeling_const_zero_bool2 :
    ¬ IsELLabeling (fun _ : CovByEdge (Finset (Fin 2)) ↦ (0 : Fin 2)) := by
  intro hEL
  let lam : EdgeLabeling (Finset (Fin 2)) (Fin 2) := fun _ ↦ 0
  let c₀ : List (Finset (Fin 2)) := [∅, {0}, {0, 1}]
  let c₁ : List (Finset (Fin 2)) := [∅, {1}, {0, 1}]
  have hc₀ : IsSaturatedChain (∅ : Finset (Fin 2)) {0, 1} c₀ :=
    isSaturatedChain_cons_cons.mpr
      ⟨bool2_cov0, isSaturatedChain_cons_cons.mpr ⟨bool2_cov01, isSaturatedChain_singleton.mpr rfl⟩⟩
  have hc₁ : IsSaturatedChain (∅ : Finset (Fin 2)) {0, 1} c₁ :=
    isSaturatedChain_cons_cons.mpr
      ⟨bool2_cov1, isSaturatedChain_cons_cons.mpr ⟨bool2_cov10, isSaturatedChain_singleton.mpr rfl⟩⟩
  have hw₀ : lam.labelSeq c₀ = [(0 : Fin 2), 0] := by
    rw [lam.labelSeq_cons_cons [{0, 1}] bool2_cov0, lam.labelSeq_cons_cons [] bool2_cov01]; rfl
  have hw₁ : lam.labelSeq c₁ = [(0 : Fin 2), 0] := by
    rw [lam.labelSeq_cons_cons [{0, 1}] bool2_cov1, lam.labelSeq_cons_cons [] bool2_cov10]; rfl
  have hasc₀ : IsAscendingLabels (lam.labelSeq c₀) := by
    rw [hw₀, isAscendingLabels_cons_cons]; exact ⟨le_rfl, isAscendingLabels_singleton 0⟩
  have hasc₁ : IsAscendingLabels (lam.labelSeq c₁) := by
    rw [hw₁, isAscendingLabels_cons_cons]; exact ⟨le_rfl, isAscendingLabels_singleton 0⟩
  obtain ⟨c, _, huniq⟩ := hEL.existsUnique_ascending (show (∅ : Finset (Fin 2)) ≤ {0, 1} by decide)
  have heq : c₀ = c₁ := (huniq c₀ ⟨hc₀, hasc₀⟩).trans (huniq c₁ ⟨hc₁, hasc₁⟩).symm
  revert heq; decide

end DiamondWitness

end Order
