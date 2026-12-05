module

public import PaperLib.Combinatorics.Digraph.OrientedPathCycle
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.SimpleGraph.CordialLabeling
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# `(2, 3)`-Cordial Digraphs and Orientation Conjectures

This module develops asymmetric `(2, 3)`-cordial labelings of oriented digraphs (`Digraph V`) on
top of `PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced` and states the canonical open
`(2, 3)`-cordial orientation conjectures for subcubic trees and oriented paths:

1. **Ternary arc differences, counts, and binary complementation**:
   the `ZMod 3` arc-difference map `PaperLib.Digraph.arcDiff` induced by `f : V → Fin 2`, the
   induced arc-set labeling `PaperLib.Digraph.inducedArcLabel`, arc-label counts
   `PaperLib.Digraph.arcLabelCount` summing to `D.arcCount`, binary complementation
   `PaperLib.Digraph.compLabel`, and count negation under arc reversal and label complementation.
2. **`(2, 3)`-cordial labelings and `(2, 3)`-cordial digraphs**:
   `PaperLib.Digraph.IsTwoThreeCordialLabeling` and `PaperLib.Digraph.IsTwoThreeCordial`,
   equivalence with `PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced` on both vertices
   and arcs, invariance under arc reversal, label complementation, and `Digraph.Iso`, cordiality of
   `⊥`, and positive and negative witnesses on `Fin 2` and `Fin 4`.
3. **Open `(2, 3)`-cordial orientation conjectures**:
   `PaperLib.Digraph.CubicTreeCordialOrientationConjecture` (every finite tree of maximum degree
   at most `3` admits a `(2, 3)`-cordial orientation) and
   `PaperLib.Digraph.OrientedPathCordialConjecture` (every orientation of a path on `n ≥ 5`
   vertices is `(2, 3)`-cordial), together with universe-polymorphic equivalences across arbitrary
   finite carriers and path representations.

## Main declarations

- `PaperLib.Digraph.arcDiff`, `PaperLib.Digraph.inducedArcLabel`,
  `PaperLib.Digraph.arcLabelCount`, `PaperLib.Digraph.arcLabelCount_eq_ncard_preimage`,
  `PaperLib.Digraph.sum_arcLabelCount`, `PaperLib.Digraph.compLabel`,
  `PaperLib.Digraph.isVertexCordialBalanced_compLabel_iff`,
  `PaperLib.Digraph.arcLabelCount_reverse`, `PaperLib.Digraph.arcLabelCount_compLabel`
- `PaperLib.Digraph.IsTwoThreeCordialLabeling`,
  `PaperLib.Digraph.isTwoThreeCordialLabeling_iff_isVertexCordialBalanced_inducedArcLabel`,
  `PaperLib.Digraph.isTwoThreeCordialLabeling_reverse_iff`,
  `PaperLib.Digraph.isTwoThreeCordialLabeling_compLabel_iff`,
  `PaperLib.Digraph.Iso.isTwoThreeCordialLabeling_iff`
- `PaperLib.Digraph.IsTwoThreeCordial`, `PaperLib.Digraph.isTwoThreeCordial_reverse_iff`,
  `PaperLib.Digraph.Iso.isTwoThreeCordial_iff`, `PaperLib.Digraph.isTwoThreeCordial_bot`
- `PaperLib.Digraph.exists_fin_two_isTwoThreeCordial_and_not_isTwoThreeCordial`,
  `PaperLib.Digraph.exists_fin_four_tournament_isTwoThreeCordial_and_not_isTwoThreeCordial`
- `PaperLib.Digraph.CubicTreeCordialOrientationConjecture`,
  `PaperLib.Digraph.cubicTreeCordialOrientationConjecture_iff_forall_fintype`,
  `PaperLib.Digraph.cubicTreeCordialOrientationConjecture_iff_forall_ncard_neighborSet`
- `PaperLib.Digraph.OrientedPathCordialConjecture`,
  `PaperLib.Digraph.orientedPathCordialConjecture_iff_forall_orientedPath`,
  `PaperLib.Digraph.orientedPathCordialConjecture_iff_forall_isOrientedPath`,
  `PaperLib.Digraph.orientedPathCordialConjecture_iff_forall_iso_pathGraph`
-/

public section

open Finset Function _root_.Digraph

namespace PaperLib.Digraph

/-! ### 1. Ternary Arc Differences, Arc-Label Counts, and Binary Complementation -/

section ArcDiffAndCompLabel
variable {V : Type*}

/-- The ternary arc difference `f v - f u` in `ZMod 3` induced by a binary vertex labeling
`f : V → Fin 2`. -/
def arcDiff (f : V → Fin 2) (u v : V) : ZMod 3 :=
  ((f v : ℕ) : ZMod 3) - ((f u : ℕ) : ZMod 3)

/-- Definitional unfolding of `PaperLib.Digraph.arcDiff`. -/
lemma arcDiff_def (f : V → Fin 2) (u v : V) :
    arcDiff f u v = ((f v : ℕ) : ZMod 3) - ((f u : ℕ) : ZMod 3) := by rfl

/-- The arc difference on a self-pair `(v, v)` is `0`. -/
@[simp] theorem arcDiff_self (f : V → Fin 2) (v : V) : arcDiff f v v = 0 := by
  rw [arcDiff_def, sub_self]

/-- Reversing the endpoints of an arc negates `arcDiff`. -/
theorem arcDiff_swap (f : V → Fin 2) (u v : V) : arcDiff f v u = - arcDiff f u v := by
  rw [arcDiff_def, arcDiff_def, neg_sub]

/-- The induced ternary labeling on `D.arcSet` sending `(u, v)` to `arcDiff f u v`. -/
def inducedArcLabel (D : Digraph V) (f : V → Fin 2) : D.arcSet → ZMod 3 :=
  fun a ↦ arcDiff f a.1.1 a.1.2

/-- Definitional unfolding of `PaperLib.Digraph.inducedArcLabel`. -/
lemma inducedArcLabel_def (D : Digraph V) (f : V → Fin 2) :
    inducedArcLabel D f = fun a ↦ arcDiff f a.1.1 a.1.2 := by rfl

/-- Evaluation of `PaperLib.Digraph.inducedArcLabel` on an arc `a : D.arcSet`. -/
@[simp, grind =] theorem inducedArcLabel_apply (D : Digraph V) (f : V → Fin 2) (a : D.arcSet) :
    inducedArcLabel D f a = arcDiff f a.1.1 a.1.2 := by rfl

/-- The number of arcs of `D` receiving label `c : ZMod 3` under `arcDiff f`. -/
noncomputable def arcLabelCount [Fintype V] (D : Digraph V) (f : V → Fin 2) (c : ZMod 3) : ℕ := by
  classical exact #(Finset.univ.filter (fun a : V × V ↦ D.Adj a.1 a.2 ∧ arcDiff f a.1 a.2 = c))

/-- Definitional unfolding of `PaperLib.Digraph.arcLabelCount`. -/
lemma arcLabelCount_def [Fintype V] (D : Digraph V) (f : V → Fin 2) (c : ZMod 3) :
    arcLabelCount D f c = by
      classical
      exact #(Finset.univ.filter (fun a : V × V ↦ D.Adj a.1 a.2 ∧ arcDiff f a.1 a.2 = c)) := by
  rfl

/-- On a decidable adjacency relation, `arcLabelCount D f c` equals the cardinality of the
filtered product finset. -/
theorem arcLabelCount_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (f : V → Fin 2) (c : ZMod 3) :
    arcLabelCount D f c =
      #(Finset.univ.filter (fun a : V × V ↦ D.Adj a.1 a.2 ∧ arcDiff f a.1 a.2 = c)) := by
  rw [arcLabelCount]; congr

/-- `arcLabelCount D f c` coincides with the fiber cardinality
`(inducedArcLabel D f ⁻¹' {c}).ncard`. -/
theorem arcLabelCount_eq_ncard_preimage [Fintype V] (D : Digraph V) (f : V → Fin 2) (c : ZMod 3) :
    arcLabelCount D f c = (inducedArcLabel D f ⁻¹' {c}).ncard := by
  classical
  have hset :
      ((Finset.univ.filter fun a : D.arcSet ↦ inducedArcLabel D f a = c) : Set D.arcSet) =
        inducedArcLabel D f ⁻¹' {c} := by
    ext a; simp
  rw [arcLabelCount_eq_card_filter, ← hset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun a ha ↦ ⟨a, (mem_arcSet_iff).mpr (Finset.mem_filter.mp ha).2.1⟩)
    (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h) (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inducedArcLabel_apply] at ha ⊢
    exact ha.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inducedArcLabel_apply] at ha
    exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_arcSet_iff).mp a.2, ha⟩, rfl⟩

/-- The counts of arcs labeled `1`, `-1`, and `0` sum to `D.arcCount`. -/
theorem sum_arcLabelCount [Fintype V] (D : Digraph V) (f : V → Fin 2) :
    arcLabelCount D f 1 + arcLabelCount D f (-1) + arcLabelCount D f 0 = D.arcCount := by
  classical
  have hpt : ∀ x : ZMod 3,
      (if x = 1 then 1 else 0) + (if x = -1 then 1 else 0) + (if x = 0 then 1 else 0) = 1 := by
    decide
  rw [arcLabelCount_eq_card_filter D, arcLabelCount_eq_card_filter D,
    arcLabelCount_eq_card_filter D, D.arcCount_eq_card_filter,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hadj : D.Adj a.1 a.2
  · simp only [hadj, true_and, ↓reduceIte]
    exact hpt (arcDiff f a.1 a.2)
  · simp [hadj]

/-- The complementary binary vertex labeling `v ↦ 1 - f v`. -/
def compLabel (f : V → Fin 2) : V → Fin 2 := fun v ↦ 1 - f v

/-- Definitional unfolding of `PaperLib.Digraph.compLabel`. -/
lemma compLabel_def (f : V → Fin 2) : compLabel f = fun v ↦ 1 - f v := by rfl

/-- Pointwise evaluation of `PaperLib.Digraph.compLabel`. -/
@[simp, grind =] theorem compLabel_apply (f : V → Fin 2) (v : V) :
    compLabel f v = 1 - f v := by rfl

/-- Applying `compLabel` twice recovers the original binary labeling. -/
@[simp] theorem compLabel_compLabel (f : V → Fin 2) : compLabel (compLabel f) = f := by
  ext v; generalize hx : f v = x; fin_cases x <;> simp [hx]

/-- `compLabel f v = 0` holds if and only if `f v = 1`. -/
theorem compLabel_eq_zero_iff (f : V → Fin 2) (v : V) :
    compLabel f v = 0 ↔ f v = 1 := by
  rw [compLabel_apply]; generalize f v = x; fin_cases x <;> simp

/-- `compLabel f v = 1` holds if and only if `f v = 0`. -/
theorem compLabel_eq_one_iff (f : V → Fin 2) (v : V) :
    compLabel f v = 1 ↔ f v = 0 := by
  rw [compLabel_apply]; generalize f v = x; fin_cases x <;> simp

/-- Replacing `f` by `compLabel f` negates `arcDiff` in `ZMod 3`. -/
@[simp] theorem arcDiff_compLabel (f : V → Fin 2) (u v : V) :
    arcDiff (compLabel f) u v = - arcDiff f u v := by
  rw [arcDiff_def, arcDiff_def, compLabel_apply, compLabel_apply]
  generalize f u = x; generalize f v = y
  fin_cases x <;> fin_cases y <;> simp

/-- Complementing a binary vertex labeling preserves and reflects
`PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced`. -/
theorem isVertexCordialBalanced_compLabel_iff [Fintype V] {f : V → Fin 2} :
    PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced (compLabel f) ↔
      PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced f := by
  let e : Fin 2 ≃ Fin 2 :=
    { toFun := fun x ↦ 1 - x
      invFun := fun x ↦ 1 - x
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  exact PaperLib.SimpleGraph.CordialLabeling.isVertexCordialBalanced_equiv_comp_iff e f

/-- Reversing all arcs negates the arc label counted by `arcLabelCount`. -/
@[simp] theorem arcLabelCount_reverse [Fintype V] (D : Digraph V) (f : V → Fin 2) (c : ZMod 3) :
    arcLabelCount D.reverse f c = arcLabelCount D f (-c) := by
  classical
  rw [arcLabelCount_eq_card_filter, arcLabelCount_eq_card_filter]
  refine Finset.card_bij (fun a _ ↦ a.swap) (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun a ha ↦ ⟨a.swap, ?_, Prod.swap_swap a⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, reverse_adj, true_and] at ha ⊢
    exact ⟨ha.1, by change arcDiff f a.2 a.1 = -c; rw [arcDiff_swap, ha.2]⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, reverse_adj, true_and] at ha ⊢
    exact ⟨ha.1, by change arcDiff f a.2 a.1 = c; rw [arcDiff_swap, ha.2, neg_neg]⟩

/-- Complementing vertex labels negates the arc label counted by `arcLabelCount`. -/
@[simp] theorem arcLabelCount_compLabel [Fintype V] (D : Digraph V) (f : V → Fin 2) (c : ZMod 3) :
    arcLabelCount D (compLabel f) c = arcLabelCount D f (-c) := by
  classical
  rw [arcLabelCount_eq_card_filter, arcLabelCount_eq_card_filter]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, arcDiff_compLabel, true_and]
  exact and_congr_right' neg_eq_iff_eq_neg

end ArcDiffAndCompLabel

/-! ### 2. `(2, 3)`-Cordial Labelings and `(2, 3)`-Cordial Digraphs -/

section TwoThreeCordial
variable {V : Type*}

private lemma exists_isVertexCordialBalanced_finTwo (W : Type*) [Fintype W] :
    ∃ f : W → Fin 2, PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced f := by
  let hg := PaperLib.SimpleGraph.CordialLabeling.IsACordialLabeling.isVertexCordialBalanced
    (PaperLib.SimpleGraph.CordialLabeling.isCordialLabeling_pathGraphCordialLabeling
      (Fintype.card W))
  let eZ : ZMod 2 ≃ Fin 2 := Equiv.refl (Fin 2)
  have hg' : PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced
      (eZ ∘ PaperLib.SimpleGraph.CordialLabeling.pathGraphCordialLabeling (Fintype.card W)) :=
    (PaperLib.SimpleGraph.CordialLabeling.isVertexCordialBalanced_equiv_comp_iff eZ _).mpr hg
  exact ⟨(eZ ∘ PaperLib.SimpleGraph.CordialLabeling.pathGraphCordialLabeling (Fintype.card W)) ∘
      Fintype.equivFin W,
    (PaperLib.SimpleGraph.CordialLabeling.isVertexCordialBalanced_comp_equiv_iff
      (Fintype.equivFin W) _).mpr hg'⟩

/-- A binary vertex labeling `f : V → Fin 2` is a **`(2, 3)`-cordial labeling** of `D` if `f` is
balanced (`PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced`) on `V` and the induced
`ZMod 3` arc labeling `arcDiff f` has label counts differing pairwise by at most `1`. -/
def IsTwoThreeCordialLabeling [Fintype V] (D : Digraph V) (f : V → Fin 2) : Prop :=
  PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced f ∧
    ∀ i j : ZMod 3, (arcLabelCount D f i : ℤ) - arcLabelCount D f j ≤ 1

/-- Definitional unfolding of `PaperLib.Digraph.IsTwoThreeCordialLabeling`. -/
lemma isTwoThreeCordialLabeling_def [Fintype V] (D : Digraph V) (f : V → Fin 2) :
    IsTwoThreeCordialLabeling D f =
      (PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced f ∧
        ∀ i j : ZMod 3, (arcLabelCount D f i : ℤ) - arcLabelCount D f j ≤ 1) := by
  rfl

/-- Characterization of `PaperLib.Digraph.IsTwoThreeCordialLabeling`. -/
@[grind =] theorem isTwoThreeCordialLabeling_iff [Fintype V] {D : Digraph V} {f : V → Fin 2} :
    IsTwoThreeCordialLabeling D f ↔
      PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced f ∧
        ∀ i j : ZMod 3, (arcLabelCount D f i : ℤ) - arcLabelCount D f j ≤ 1 := by
  rfl

/-- `f` is a `(2, 3)`-cordial labeling of `D` if and only if both `f` and `inducedArcLabel D f`
satisfy `PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced`. -/
theorem isTwoThreeCordialLabeling_iff_isVertexCordialBalanced_inducedArcLabel [Fintype V]
    (D : Digraph V) [Fintype D.arcSet] {f : V → Fin 2} :
    IsTwoThreeCordialLabeling D f ↔
      PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced f ∧
        PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced (inducedArcLabel D f) := by
  rw [isTwoThreeCordialLabeling_iff,
    PaperLib.SimpleGraph.CordialLabeling.isVertexCordialBalanced_iff
      (f := inducedArcLabel D f)]
  refine and_congr_right' (forall₂_congr fun i j ↦ ?_)
  have hi := arcLabelCount_eq_ncard_preimage D f i
  have hj := arcLabelCount_eq_ncard_preimage D f j
  omega

/-- Arc reversal preserves and reflects `(2, 3)`-cordial labelings. -/
@[simp] theorem isTwoThreeCordialLabeling_reverse_iff [Fintype V] {D : Digraph V}
    {f : V → Fin 2} :
    IsTwoThreeCordialLabeling D.reverse f ↔ IsTwoThreeCordialLabeling D f := by
  simp only [isTwoThreeCordialLabeling_iff, arcLabelCount_reverse]
  exact and_congr_right' ⟨fun h i j ↦ by simpa using h (-i) (-j), fun h i j ↦ h (-i) (-j)⟩

/-- Label complementation preserves and reflects `(2, 3)`-cordial labelings. -/
@[simp] theorem isTwoThreeCordialLabeling_compLabel_iff [Fintype V] {D : Digraph V}
    {f : V → Fin 2} :
    IsTwoThreeCordialLabeling D (compLabel f) ↔ IsTwoThreeCordialLabeling D f := by
  simp only [isTwoThreeCordialLabeling_iff, isVertexCordialBalanced_compLabel_iff,
    arcLabelCount_compLabel]
  exact and_congr_right' ⟨fun h i j ↦ by simpa using h (-i) (-j), fun h i j ↦ h (-i) (-j)⟩

/-- Digraph isomorphisms preserve and reflect `(2, 3)`-cordial labelings. -/
theorem Iso.isTwoThreeCordialLabeling_iff {W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (f : W → Fin 2) :
    IsTwoThreeCordialLabeling D (f ∘ φ) ↔ IsTwoThreeCordialLabeling E f := by
  classical
  have harc (c : ZMod 3) : arcLabelCount D (f ∘ φ) c = arcLabelCount E f c := by
    rw [arcLabelCount_eq_card_filter, arcLabelCount_eq_card_filter]
    refine Finset.card_bij (fun a _ ↦ (φ a.1, φ a.2)) (fun a ha ↦ ?_)
      (fun a₁ _ a₂ _ h ↦ Prod.ext (φ.injective (Prod.ext_iff.mp h).1)
        (φ.injective (Prod.ext_iff.mp h).2))
      (fun b hb ↦ ⟨(φ.symm b.1, φ.symm b.2), ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨φ.map_rel_iff.mpr ha.1, ha.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact ⟨φ.map_rel_iff.mp (by simpa using hb.1), by simpa [arcDiff_def] using hb.2⟩
  have hfr : PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced (f ∘ φ) ↔
      PaperLib.SimpleGraph.CordialLabeling.IsVertexCordialBalanced f :=
    PaperLib.SimpleGraph.CordialLabeling.isVertexCordialBalanced_comp_equiv_iff φ.toEquiv f
  rw [PaperLib.Digraph.isTwoThreeCordialLabeling_iff,
    PaperLib.Digraph.isTwoThreeCordialLabeling_iff, hfr]
  refine and_congr_right' (forall₂_congr fun i j ↦ ?_)
  rw [harc i, harc j]

/-- Digraph isomorphisms transport `(2, 3)`-cordial labelings along `φ.symm`. -/
theorem Iso.isTwoThreeCordialLabeling_symm_iff {W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (f : V → Fin 2) :
    IsTwoThreeCordialLabeling E (f ∘ φ.symm) ↔ IsTwoThreeCordialLabeling D f := by
  simpa using Iso.isTwoThreeCordialLabeling_iff (D := E) (E := D) φ.symm f

/-- An oriented digraph `D` on a finite vertex type is **`(2, 3)`-cordial** if it admits at least
one `(2, 3)`-cordial binary vertex labeling. -/
def IsTwoThreeCordial [Fintype V] (D : Digraph V) : Prop :=
  D.IsOriented ∧ ∃ f : V → Fin 2, IsTwoThreeCordialLabeling D f

/-- Definitional unfolding of `PaperLib.Digraph.IsTwoThreeCordial`. -/
lemma isTwoThreeCordial_def [Fintype V] (D : Digraph V) :
    IsTwoThreeCordial D =
      (D.IsOriented ∧ ∃ f : V → Fin 2, IsTwoThreeCordialLabeling D f) := by
  rfl

/-- Characterization of `PaperLib.Digraph.IsTwoThreeCordial`. -/
@[grind =] theorem isTwoThreeCordial_iff [Fintype V] {D : Digraph V} :
    IsTwoThreeCordial D ↔ D.IsOriented ∧ ∃ f : V → Fin 2, IsTwoThreeCordialLabeling D f := by
  rfl

/-- Arc reversal preserves and reflects `(2, 3)`-cordiality. -/
@[simp] theorem isTwoThreeCordial_reverse_iff [Fintype V] {D : Digraph V} :
    IsTwoThreeCordial D.reverse ↔ IsTwoThreeCordial D := by
  simp only [isTwoThreeCordial_iff, isOriented_reverse_iff, isTwoThreeCordialLabeling_reverse_iff]

/-- Digraph isomorphisms preserve and reflect `(2, 3)`-cordiality. -/
theorem Iso.isTwoThreeCordial_iff {W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsTwoThreeCordial D ↔ IsTwoThreeCordial E := by
  rw [PaperLib.Digraph.isTwoThreeCordial_iff, PaperLib.Digraph.isTwoThreeCordial_iff,
    φ.isOriented_iff]
  exact and_congr_right'
    ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ φ.symm, (Iso.isTwoThreeCordialLabeling_symm_iff φ f).mpr hf⟩,
      fun ⟨f, hf⟩ ↦ ⟨f ∘ φ, (Iso.isTwoThreeCordialLabeling_iff φ f).mpr hf⟩⟩

/-- Every empty digraph `⊥` on a finite vertex type is `(2, 3)`-cordial. -/
@[simp] theorem isTwoThreeCordial_bot [Fintype V] : IsTwoThreeCordial (⊥ : Digraph V) := by
  classical
  rw [isTwoThreeCordial_iff]
  obtain ⟨f, hf⟩ := exists_isVertexCordialBalanced_finTwo V
  refine ⟨isOriented_bot, f, isTwoThreeCordialLabeling_iff.mpr ⟨hf, fun i j ↦ ?_⟩⟩
  have hi : arcLabelCount (⊥ : Digraph V) f i = 0 := by
    rw [arcLabelCount_eq_card_filter (⊥ : Digraph V)]; exact Finset.card_eq_zero.mpr (by ext; simp)
  have hj : arcLabelCount (⊥ : Digraph V) f j = 0 := by
    rw [arcLabelCount_eq_card_filter (⊥ : Digraph V)]; exact Finset.card_eq_zero.mpr (by ext; simp)
  rw [hi, hj]; simp

end TwoThreeCordial

/-! ### 3. Finite Benchmark Witnesses -/

section Witnesses

private def dirArcFinTwo : Digraph (Fin 2) where Adj u v := u = 0 ∧ v = 1

private instance : DecidableRel dirArcFinTwo.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))

private def transTourFinFour : Digraph (Fin 4) where Adj u v := u < v

private instance : DecidableRel transTourFinFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u < v))

private def nonCordialTourFinFour : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)

private instance : DecidableRel nonCordialTourFinFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)))

private lemma card_filter_fin_four (g : Fin 4 → Fin 2) (c : Fin 2) :
    #(Finset.univ.filter fun v : Fin 4 ↦ g v = c) =
      (if g 0 = c then 1 else 0) + (if g 1 = c then 1 else 0) +
        (if g 2 = c then 1 else 0) + (if g 3 = c then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_four]

private lemma arcLabelCount_fin_four (D : Digraph (Fin 4)) [DecidableRel D.Adj]
    (g : Fin 4 → Fin 2) (c : ZMod 3) :
    arcLabelCount D g c =
      ∑ u : Fin 4,
        ((if D.Adj u 0 ∧ arcDiff g u 0 = c then 1 else 0) +
          (if D.Adj u 1 ∧ arcDiff g u 1 = c then 1 else 0) +
          (if D.Adj u 2 ∧ arcDiff g u 2 = c then 1 else 0) +
          (if D.Adj u 3 ∧ arcDiff g u 3 = c then 1 else 0)) := by
  rw [arcLabelCount_eq_card_filter D, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fin.sum_univ_four]

/-- Nontrivial positive and negative witnesses on `Fin 2` for `PaperLib.Digraph.IsTwoThreeCordial`:
the single-arc tournament on `Fin 2` is `(2, 3)`-cordial, whereas the loopless complete digraph on
`Fin 2` is not `(2, 3)`-cordial. -/
theorem exists_fin_two_isTwoThreeCordial_and_not_isTwoThreeCordial :
    (∃ D : Digraph (Fin 2), D ≠ ⊥ ∧ D.IsTournament ∧ IsTwoThreeCordial D) ∧
      ∃ E : Digraph (Fin 2), E.IsLoopless ∧ ¬ IsTwoThreeCordial E := by
  have hD_tour : dirArcFinTwo.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    refine ⟨by decide, fun u v _ ↦ ?_⟩; fin_cases u <;> fin_cases v <;> simp_all [dirArcFinTwo]
  have hD_ne : dirArcFinTwo ≠ ⊥ := fun h ↦ by
    have hadj : dirArcFinTwo.Adj 0 1 := ⟨rfl, rfl⟩; rw [h] at hadj; exact hadj
  have hD_cord : IsTwoThreeCordial dirArcFinTwo := by
    rw [isTwoThreeCordial_iff]
    refine ⟨hD_tour.isOriented, id, isTwoThreeCordialLabeling_iff.mpr ⟨?_, fun i j ↦ ?_⟩⟩
    · rw [PaperLib.SimpleGraph.CordialLabeling.isVertexCordialBalanced_iff_card_filter]
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    · rw [arcLabelCount_eq_card_filter dirArcFinTwo id i,
        arcLabelCount_eq_card_filter dirArcFinTwo id j, Finset.card_filter, Finset.card_filter,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, arcDiff_def, dirArcFinTwo]
      fin_cases i <;> fin_cases j <;> decide
  refine ⟨⟨dirArcFinTwo, hD_ne, hD_tour, hD_cord⟩,
    ⟨(⊤ : Digraph (Fin 2)).loopless, isLoopless_loopless ⊤, fun h ↦ ?_⟩⟩
  rw [isTwoThreeCordial_iff] at h
  exact h.1 ⟨trivial, Fin.zero_ne_one⟩ ⟨trivial, Fin.zero_ne_one.symm⟩

/-- Nontrivial positive and negative tournament witnesses on `Fin 4` for
`PaperLib.Digraph.IsTwoThreeCordial`: the transitive tournament on `Fin 4` is `(2, 3)`-cordial,
whereas `nonCordialTourFinFour` is a tournament on `Fin 4` that is not `(2, 3)`-cordial. -/
theorem exists_fin_four_tournament_isTwoThreeCordial_and_not_isTwoThreeCordial :
    (∃ D : Digraph (Fin 4), D.IsTournament ∧ IsTwoThreeCordial D) ∧
      ∃ E : Digraph (Fin 4), E.IsTournament ∧ ¬ IsTwoThreeCordial E := by
  have hT_tour : transTourFinFour.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    exact ⟨by decide, fun u v hne ↦ ⟨lt_asymm, (lt_or_gt_of_ne hne.symm).resolve_left⟩⟩
  have hNC_tour : nonCordialTourFinFour.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    refine ⟨by decide, fun u v _ ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [nonCordialTourFinFour]
  let f : Fin 4 → Fin 2 := fun x ↦ if x = 1 ∨ x = 2 then 1 else 0
  have hT_cord : IsTwoThreeCordial transTourFinFour := by
    rw [isTwoThreeCordial_iff]
    refine ⟨hT_tour.isOriented, f, isTwoThreeCordialLabeling_iff.mpr ⟨?_, fun i j ↦ ?_⟩⟩
    · rw [PaperLib.SimpleGraph.CordialLabeling.isVertexCordialBalanced_iff_card_filter]
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    · rw [arcLabelCount_fin_four transTourFinFour f i, arcLabelCount_fin_four transTourFinFour f j,
        Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [arcDiff_def, transTourFinFour, f]
      fin_cases i <;> fin_cases j <;> decide
  refine ⟨⟨transTourFinFour, hT_tour, hT_cord⟩,
    ⟨nonCordialTourFinFour, hNC_tour, fun h ↦ ?_⟩⟩
  rw [isTwoThreeCordial_iff] at h
  rcases h with ⟨_, g, hg⟩
  rw [isTwoThreeCordialLabeling_iff] at hg
  rcases hg with ⟨hgV, hgA⟩
  rw [PaperLib.SimpleGraph.CordialLabeling.isVertexCordialBalanced_iff_card_filter] at hgV
  have hgV01 := hgV 0 1
  have hgV10 := hgV 1 0
  rw [card_filter_fin_four g 0, card_filter_fin_four g 1] at hgV01 hgV10
  have hg1 := hgA 1 (-1)
  have hg2 := hgA (-1) 1
  rw [arcLabelCount_fin_four nonCordialTourFinFour g 1,
    arcLabelCount_fin_four nonCordialTourFinFour g (-1), Fin.sum_univ_four, Fin.sum_univ_four]
    at hg1 hg2
  simp only [arcDiff_def, nonCordialTourFinFour] at hg1 hg2
  generalize g 0 = b₀ at hgV01 hgV10 hg1 hg2
  generalize g 1 = b₁ at hgV01 hgV10 hg1 hg2
  generalize g 2 = b₂ at hgV01 hgV10 hg1 hg2
  generalize g 3 = b₃ at hgV01 hgV10 hg1 hg2
  revert b₀ b₁ b₂ b₃ hgV01 hgV10 hg1 hg2
  decide

end Witnesses

/-! ### 4. Open `(2, 3)`-Cordial Orientation Conjectures and Equivalences -/

section OpenConjectures

private lemma isOrientationOf_mapEquiv_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (D : Digraph V) :
    (D.mapEquiv φ.toEquiv).IsOrientationOf H ↔ D.IsOrientationOf G := by
  rw [isOrientationOf_iff, isOrientationOf_iff, (D.isoMapEquiv φ.toEquiv).isOriented_iff,
    toSimpleGraphInclusive_mapEquiv]
  refine and_congr_right' ⟨fun hG ↦ ?_, fun hG ↦ ?_⟩
  · ext u v
    have h := (congrArg (fun K : SimpleGraph W ↦ K.Adj (φ u) (φ v)) hG).to_iff
    rw [Equiv.simpleGraph_apply, SimpleGraph.comap_adj] at h
    change D.toSimpleGraphInclusive.Adj (φ.toEquiv.symm (φ.toEquiv u))
      (φ.toEquiv.symm (φ.toEquiv v)) ↔ H.Adj (φ u) (φ v) at h
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, φ.map_rel_iff] at h
    exact h
  · ext u v
    rw [Equiv.simpleGraph_apply, SimpleGraph.comap_adj, hG]
    exact φ.symm.map_rel_iff

private lemma exists_isOrientationOf_isTwoThreeCordial_of_iso {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (h : ∃ D : Digraph V, D.IsOrientationOf G ∧ IsTwoThreeCordial D) :
    ∃ E : Digraph W, E.IsOrientationOf H ∧ IsTwoThreeCordial E := by
  obtain ⟨D, hD, hC⟩ := h
  exact ⟨D.mapEquiv φ.toEquiv, (isOrientationOf_mapEquiv_iff φ D).mpr hD,
    (Iso.isTwoThreeCordial_iff (D.isoMapEquiv φ.toEquiv)).mp hC⟩

/-- **Subcubic Tree Cordial Orientation Conjecture** (Beasley, 2022, open): every finite tree `T`
of maximum degree at most `3` admits a `(2, 3)`-cordial orientation. -/
def CubicTreeCordialOrientationConjecture : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
    T.IsTree → T.maxDegree ≤ 3 →
      ∃ D : Digraph (Fin n), D.IsOrientationOf T ∧ IsTwoThreeCordial D

/-- Definitional unfolding of `PaperLib.Digraph.CubicTreeCordialOrientationConjecture`. -/
lemma cubicTreeCordialOrientationConjecture_def :
    CubicTreeCordialOrientationConjecture =
      ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        T.IsTree → T.maxDegree ≤ 3 →
          ∃ D : Digraph (Fin n), D.IsOrientationOf T ∧ IsTwoThreeCordial D := by
  rfl

/-- `PaperLib.Digraph.CubicTreeCordialOrientationConjecture` holds if and only if every finite tree
of maximum degree at most `3` on any finite vertex type `V : Type u` admits a `(2, 3)`-cordial
orientation. -/
theorem cubicTreeCordialOrientationConjecture_iff_forall_fintype.{u} :
    CubicTreeCordialOrientationConjecture ↔
      ∀ {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
        T.IsTree → T.maxDegree ≤ 3 →
          ∃ D : Digraph V, D.IsOrientationOf T ∧ IsTwoThreeCordial D := by
  rw [cubicTreeCordialOrientationConjecture_def]
  constructor
  · intro h V _ T _ hT hdeg
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let φ : T.comap e ≃g T := SimpleGraph.Iso.comap e T
    exact exists_isOrientationOf_isTwoThreeCordial_of_iso φ
      (h (Fintype.card V) (T.comap e) (φ.isTree_iff.mpr hT) (φ.maxDegree_eq ▸ hdeg))
  · intro h n T _ hT hdeg
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let φ : T.comap e ≃g T := SimpleGraph.Iso.comap e T
    exact exists_isOrientationOf_isTwoThreeCordial_of_iso φ
      (h (T.comap e) (φ.isTree_iff.mpr hT) (φ.maxDegree_eq ▸ hdeg))

/-- Decidability-free neighborhood-cardinality equivalence for
`PaperLib.Digraph.CubicTreeCordialOrientationConjecture`. -/
theorem cubicTreeCordialOrientationConjecture_iff_forall_ncard_neighborSet.{u} :
    CubicTreeCordialOrientationConjecture ↔
      ∀ {V : Type u} [Fintype V] (T : SimpleGraph V),
        T.IsTree → (∀ v : V, (T.neighborSet v).ncard ≤ 3) →
          ∃ D : Digraph V, D.IsOrientationOf T ∧ IsTwoThreeCordial D := by
  rw [cubicTreeCordialOrientationConjecture_iff_forall_fintype.{u}]
  constructor
  · intro h V _ T hT hdeg
    classical
    refine h T hT (T.maxDegree_le_of_forall_degree_le 3 fun v ↦ ?_)
    have hnc : (T.neighborSet v).ncard = T.degree v := by
      have hc := congrArg Set.ncard (T.coe_neighborFinset v)
      rw [Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree] at hc
      exact hc.symm
    exact hnc ▸ hdeg v
  · intro h V _ T _ hT hdeg
    refine h T hT fun v ↦ ?_
    classical
    have hnc : (T.neighborSet v).ncard = T.degree v := by
      have hc := congrArg Set.ncard (T.coe_neighborFinset v)
      rw [Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree] at hc
      exact hc.symm
    exact hnc.symm ▸ (T.degree_le_maxDegree v).trans hdeg

/-- **Oriented Path Cordiality Conjecture** (Beasley, 2022, open): every orientation of the path
graph on `n ≥ 5` vertices is `(2, 3)`-cordial. -/
def OrientedPathCordialConjecture : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ D : Digraph (Fin n),
    D.IsOrientationOf (SimpleGraph.pathGraph n) → IsTwoThreeCordial D

/-- Definitional unfolding of `PaperLib.Digraph.OrientedPathCordialConjecture`. -/
lemma orientedPathCordialConjecture_def :
    OrientedPathCordialConjecture =
      ∀ (n : ℕ), 5 ≤ n → ∀ D : Digraph (Fin n),
        D.IsOrientationOf (SimpleGraph.pathGraph n) → IsTwoThreeCordial D := by
  rfl

/-- `PaperLib.Digraph.OrientedPathCordialConjecture` holds if and only if every canonical oriented
path `orientedPath k dirs` of length `k ≥ 4` (`k + 1 ≥ 5` vertices) is `(2, 3)`-cordial. -/
theorem orientedPathCordialConjecture_iff_forall_orientedPath :
    OrientedPathCordialConjecture ↔
      ∀ (k : ℕ), 4 ≤ k → ∀ dirs : Fin k → Bool, IsTwoThreeCordial (orientedPath k dirs) := by
  rw [orientedPathCordialConjecture_def]
  constructor
  · intro h k hk dirs
    exact h (k + 1) (by omega) (orientedPath k dirs) (orientedPath_isOrientationOf_pathGraph k dirs)
  · intro h n hn D hD
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨dirs, rfl⟩ := exists_eq_orientedPath_of_isOrientationOf hD
    exact h k (by omega) dirs

/-- `PaperLib.Digraph.OrientedPathCordialConjecture` holds if and only if every abstract oriented
path `D : Digraph V` on a finite vertex type `V : Type u` of cardinality at least `5` is
`(2, 3)`-cordial. -/
theorem orientedPathCordialConjecture_iff_forall_isOrientedPath.{u} :
    OrientedPathCordialConjecture ↔
      ∀ {V : Type u} [Fintype V] (D : Digraph V),
        5 ≤ Fintype.card V → D.IsOrientedPath → IsTwoThreeCordial D := by
  rw [orientedPathCordialConjecture_iff_forall_orientedPath]
  constructor
  · intro h V _ D hcard hD
    obtain ⟨dirs, ⟨φ⟩⟩ := hD.exists_iso_orientedPath (by omega)
    exact (Iso.isTwoThreeCordial_iff φ).mpr (h (Fintype.card V - 1) (by omega) dirs)
  · intro h k hk dirs
    let e : Fin (k + 1) ≃ ULift.{u} (Fin (k + 1)) := Equiv.ulift.symm
    let φ := (orientedPath k dirs).isoMapEquiv e
    exact (Iso.isTwoThreeCordial_iff φ).mpr
      (h ((orientedPath k dirs).mapEquiv e) (by simp; omega)
        (φ.isOrientedPath_iff.mp (isOrientedPath_orientedPath k dirs)))

/-- `PaperLib.Digraph.OrientedPathCordialConjecture` holds if and only if for every finite vertex
type `V : Type u` of cardinality at least `5` and every simple graph `P` on `V` isomorphic to
`SimpleGraph.pathGraph (Fintype.card V)`, every orientation of `P` is `(2, 3)`-cordial. -/
theorem orientedPathCordialConjecture_iff_forall_iso_pathGraph.{u} :
    OrientedPathCordialConjecture ↔
      ∀ {V : Type u} [Fintype V] (P : SimpleGraph V),
        5 ≤ Fintype.card V → Nonempty (P ≃g SimpleGraph.pathGraph (Fintype.card V)) →
          ∀ D : Digraph V, D.IsOrientationOf P → IsTwoThreeCordial D := by
  rw [orientedPathCordialConjecture_def]
  constructor
  · intro h V _ P hcard ⟨φ⟩ D hD
    exact (Iso.isTwoThreeCordial_iff (D.isoMapEquiv φ.toEquiv)).mpr
      (h (Fintype.card V) hcard (D.mapEquiv φ.toEquiv)
        ((isOrientationOf_mapEquiv_iff φ D).mpr hD))
  · intro h n hn D hD
    let V := ULift.{u} (Fin n)
    have hcard : Fintype.card V = n := (Fintype.card_ulift (Fin n)).trans (Fintype.card_fin n)
    let e : V ≃ Fin (Fintype.card V) := Equiv.ulift.trans (finCongr hcard.symm)
    let P : SimpleGraph V := (SimpleGraph.pathGraph (Fintype.card V)).comap e
    let φ₁ : P ≃g SimpleGraph.pathGraph (Fintype.card V) := SimpleGraph.Iso.comap e _
    let φ₂ : SimpleGraph.pathGraph n ≃g P :=
      { toEquiv := Equiv.ulift.symm
        map_rel_iff' := by
          intro i j
          simp only [P, e, SimpleGraph.comap_adj, SimpleGraph.pathGraph_adj, Equiv.coe_trans,
            Function.comp_apply, Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast] }
    exact (Iso.isTwoThreeCordial_iff (D.isoMapEquiv φ₂.toEquiv)).mpr
      (h P (hcard.symm ▸ hn) ⟨φ₁⟩ (D.mapEquiv φ₂.toEquiv)
        ((isOrientationOf_mapEquiv_iff φ₂ D).mpr hD))

end OpenConjectures

end PaperLib.Digraph
end
