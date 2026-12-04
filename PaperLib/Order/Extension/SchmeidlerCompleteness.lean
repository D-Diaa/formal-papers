/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Extension.PreferenceContour
public import PaperLib.Order.Extension.RichterPeleg
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Schmeidler's Completeness Theorem and the Lexicographic Continuity/Richter–Peleg Obstruction

This module establishes two classical results in order representation theory on canonical
`Mathlib` and `PaperLib` carriers under standard Lean axioms:

1. **Schmeidler's Completeness Theorem (1971)**: on any preconnected (in particular, connected)
   topological space $X$, every preorder $R$ admitting at least one strict comparison
   `Order.StrictPart R a b` whose weak upper and lower contour sets are closed and whose strict
   upper and lower contour sets are open is complete (`∀ x y, R x y ∨ R y x`). Sharpness
   counterexamples show that neither nontriviality (`Order.StrictPart R` nonempty) nor
   connectedness can be omitted.
2. **Debreu–Bridges–Mehta Lexicographic Obstruction**: the lexicographic linear order on
   $\mathbb{R} \times_{\mathrm{lex}} \mathrm{Bool}$ admits a total multi-utility representation
   (`Order.IsMultiUtility`), yet admits neither a single Richter–Peleg utility
   (`Order.IsRichterPelegUtility`) nor a Richter–Peleg multi-utility representation
   (`Order.IsRichterPelegMultiUtility`).

## Main results

- `PaperLib.Order.schmeidler_total_of_preconnected`,
  `PaperLib.Order.schmeidler_stdTotal_of_connected`,
  `PaperLib.Order.schmeidler_isPreferenceRel_of_connected`: Schmeidler's completeness theorem for
  preorders with closed weak contours, open strict contours, and nonempty `Order.StrictPart`.
- `PaperLib.Order.exists_connected_empty_strictPart_not_total_real`,
  `PaperLib.Order.exists_disconnected_nontrivial_not_total_fin3`: sharpness counterexamples on
  `ℝ` and `Fin 3`.
- `PaperLib.Order.not_exists_isRichterPelegUtility_lex_real_bool`,
  `PaperLib.Order.not_exists_isRichterPelegMultiUtility_lex_real_bool`,
  `PaperLib.Order.exists_isMultiUtility_not_exists_isRichterPelegUtility_lex_real_bool`: the
  lexicographic obstruction on $\mathbb{R} \times_{\mathrm{lex}} \mathrm{Bool}$.

## References

* David Schmeidler, *A Condition for the Completeness of Partial Preference Relations*,
  Econometrica **39** (1971), no. 2, 403–404, `doi:10.2307/1913353`.
* Douglas S. Bridges and Ghanshyam B. Mehta, *Representations of Preference Orderings*,
  Lecture Notes in Economics and Mathematical Systems, vol. 422, Springer-Verlag, Berlin, 1995,
  `ISBN 978-3-540-58839-9`, `Zbl 0836.90017`.
* Gérard Debreu, *Representation of a preference ordering by a numerical function*, in *Decision
  Processes*, Wiley, New York, 1954, pp. 159–165, `Zbl 0058.13803`.
* Özgür Evren and Efe A. Ok, *On the multi-utility representation of preference relations*,
  Journal of Mathematical Economics **47** (2011), no. 4–5, 554–563,
  `doi:10.1016/j.jmateco.2011.07.003`, `MR2833072`, `Zbl 1236.91054`.
-/

public section

open Set
open Order (IsMultiUtility IsPreferenceRel IsRichterPelegMultiUtility IsRichterPelegUtility
  StrictPart exists_isMultiUtility lowerContourSet mem_lowerContourSet_iff
  mem_strictLowerContourSet_iff mem_strictUpperContourSet_iff mem_upperContourSet_iff
  strictLowerContourSet strictPart_flip strictPart_iff strictPart_irrefl strictUpperContourSet
  upperContourSet)

namespace PaperLib.Order

section Schmeidler

/-- Clopen covering step of Schmeidler's theorem: if $R$ is a preorder on a preconnected space $X$
with closed weak contour sets and open strict contour sets, then for every strict pair
`StrictPart R x y` and every $z \in X$, either `StrictPart R z y` or `StrictPart R x z`. -/
private lemma strictPart_or_strictPart_of_preconnected {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {R : X → X → Prop} [IsPreorder X R]
    (hclosed : ∀ x : X, IsClosed (upperContourSet R x) ∧ IsClosed (lowerContourSet R x))
    (hopen : ∀ x : X, IsOpen (strictUpperContourSet R x) ∧ IsOpen (strictLowerContourSet R x))
    {x y : X} (hxy : StrictPart R x y) (z : X) :
    StrictPart R z y ∨ StrictPart R x z := by
  have heq : upperContourSet R y ∪ lowerContourSet R x =
      strictUpperContourSet R y ∪ strictLowerContourSet R x := by
    ext u
    simp only [mem_union, mem_upperContourSet_iff, mem_lowerContourSet_iff,
      mem_strictUpperContourSet_iff, mem_strictLowerContourSet_iff]
    refine ⟨?_, fun h ↦ h.imp (fun hu ↦ (strictPart_iff.mp hu).1)
      (fun hu ↦ (strictPart_iff.mp hu).1)⟩
    rintro (huy | hxu)
    · by_cases hyu : R y u
      · exact Or.inr (hxy.trans_rel hyu)
      · exact Or.inl (strictPart_iff.mpr ⟨huy, hyu⟩)
    · by_cases hux : R u x
      · exact Or.inl (StrictPart.of_rel_trans hux hxy)
      · exact Or.inr (strictPart_iff.mpr ⟨hxu, hux⟩)
  have huniv : strictUpperContourSet R y ∪ strictLowerContourSet R x = univ :=
    IsClopen.eq_univ
      ⟨heq ▸ ((hclosed y).1.union (hclosed x).2), (hopen y).1.union (hopen x).2⟩
      ⟨x, Or.inl (mem_strictUpperContourSet_iff.mpr hxy)⟩
  have hz : z ∈ strictUpperContourSet R y ∪ strictLowerContourSet R x := huniv ▸ mem_univ z
  exact hz

/-- Incomparability refutation step of Schmeidler's theorem when $z$ lies strictly below $b$. -/
private lemma not_incomparable_of_strictPart_right {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {R : X → X → Prop} [IsPreorder X R]
    (hclosed : ∀ x : X, IsClosed (upperContourSet R x) ∧ IsClosed (lowerContourSet R x))
    (hopen : ∀ x : X, IsOpen (strictUpperContourSet R x) ∧ IsOpen (strictLowerContourSet R x))
    {z w b : X} (hzb : StrictPart R z b) (hnzw : ¬ R z w) (hnwz : ¬ R w z) : False := by
  have hwb : StrictPart R w b :=
    (strictPart_or_strictPart_of_preconnected hclosed hopen hzb w).resolve_right
      fun hzw ↦ hnzw (strictPart_iff.mp hzw).1
  have heq : lowerContourSet R z ∩ lowerContourSet R w =
      strictLowerContourSet R z ∩ strictLowerContourSet R w := by
    ext u
    simp only [mem_inter_iff, mem_lowerContourSet_iff, mem_strictLowerContourSet_iff]
    refine ⟨fun ⟨hzu, hwu⟩ ↦
      ⟨strictPart_iff.mpr ⟨hzu, fun huz ↦ hnwz (IsTrans.trans w u z hwu huz)⟩,
        strictPart_iff.mpr ⟨hwu, fun huw ↦ hnzw (IsTrans.trans z u w hzu huw)⟩⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨(strictPart_iff.mp h₁).1, (strictPart_iff.mp h₂).1⟩⟩
  have huniv : strictLowerContourSet R z ∩ strictLowerContourSet R w = univ :=
    IsClopen.eq_univ
      ⟨heq ▸ ((hclosed z).2.inter (hclosed w).2), (hopen z).2.inter (hopen w).2⟩
      ⟨b, mem_strictLowerContourSet_iff.mpr hzb, mem_strictLowerContourSet_iff.mpr hwb⟩
  have hzz : z ∈ strictLowerContourSet R z ∩ strictLowerContourSet R w := huniv ▸ mem_univ z
  exact strictPart_irrefl R z (mem_strictLowerContourSet_iff.mp hzz.1)

/-- **Schmeidler's Completeness Theorem (1971)**: on a preconnected topological space $X$, every
preorder $R$ admitting at least one strict comparison `Order.StrictPart R a b` whose weak
upper and lower contour sets are closed and whose strict upper and lower contour sets are open is
complete ($\forall x, y \in X,\, R(x, y) \vee R(y, x)$). -/
theorem schmeidler_total_of_preconnected {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {R : X → X → Prop} [IsPreorder X R] (hstrict : ∃ a b : X, StrictPart R a b)
    (hclosed : ∀ x : X, IsClosed (upperContourSet R x) ∧ IsClosed (lowerContourSet R x))
    (hopen : ∀ x : X, IsOpen (strictUpperContourSet R x) ∧ IsOpen (strictLowerContourSet R x)) :
    ∀ x y : X, R x y ∨ R y x := by
  rcases hstrict with ⟨a, b, hab⟩
  intro z w
  by_contra h
  rcases not_or.mp h with ⟨hnzw, hnwz⟩
  rcases strictPart_or_strictPart_of_preconnected hclosed hopen hab z with hzb | haz
  · exact not_incomparable_of_strictPart_right hclosed hopen hzb hnzw hnwz
  · have : Std.Refl (flip R) := ⟨fun x ↦ Std.Refl.refl (r := R) x⟩
    have : IsTrans X (flip R) := ⟨fun _ _ _ h₁ h₂ ↦ IsTrans.trans (r := R) _ _ _ h₂ h₁⟩
    have : IsPreorder X (flip R) := {}
    have hza : StrictPart (flip R) z a := by rw [strictPart_flip]; exact haz
    exact not_incomparable_of_strictPart_right (R := flip R)
      (fun x ↦ (hclosed x).symm) (fun x ↦ (hopen x).symm) hza hnwz hnzw

/-- Connected-space `Std.Total` corollary of Schmeidler's completeness theorem. -/
theorem schmeidler_stdTotal_of_connected {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {R : X → X → Prop} [IsPreorder X R] (hstrict : ∃ a b : X, StrictPart R a b)
    (hclosed : ∀ x : X, IsClosed (upperContourSet R x) ∧ IsClosed (lowerContourSet R x))
    (hopen : ∀ x : X, IsOpen (strictUpperContourSet R x) ∧ IsOpen (strictLowerContourSet R x)) :
    Std.Total R :=
  ⟨schmeidler_total_of_preconnected hstrict hclosed hopen⟩

/-- Connected-space `Order.IsPreferenceRel` corollary of Schmeidler's completeness theorem. -/
theorem schmeidler_isPreferenceRel_of_connected {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {R : X → X → Prop} [IsPreorder X R] (hstrict : ∃ a b : X, StrictPart R a b)
    (hclosed : ∀ x : X, IsClosed (upperContourSet R x) ∧ IsClosed (lowerContourSet R x))
    (hopen : ∀ x : X, IsOpen (strictUpperContourSet R x) ∧ IsOpen (strictLowerContourSet R x)) :
    IsPreferenceRel R :=
  ⟨schmeidler_total_of_preconnected hstrict hclosed hopen, IsTrans.trans⟩

/-- Sharpness of the nontriviality hypothesis in Schmeidler's theorem: on the connected space
$\mathbb{R}$, equality `Eq` is a preorder with closed weak contour sets and open strict contour
sets, has empty `Order.StrictPart`, and fails completeness. -/
theorem exists_connected_empty_strictPart_not_total_real :
    ConnectedSpace ℝ ∧ ∃ R : ℝ → ℝ → Prop, IsPreorder ℝ R ∧
      (∀ x : ℝ, IsClosed (upperContourSet R x) ∧ IsClosed (lowerContourSet R x)) ∧
      (∀ x : ℝ, IsOpen (strictUpperContourSet R x) ∧ IsOpen (strictLowerContourSet R x)) ∧
      (¬ ∃ a b : ℝ, StrictPart R a b) ∧ ¬ Std.Total R := by
  refine ⟨{ toPreconnectedSpace := inferInstance, toNonempty := ⟨0⟩ },
    (· = ·), inferInstance, ?_, ?_, ?_, ?_⟩
  · intro x
    have hU : upperContourSet (· = · : ℝ → ℝ → Prop) x = {x} := by
      ext y; exact mem_upperContourSet_iff
    have hL : lowerContourSet (· = · : ℝ → ℝ → Prop) x = {x} := by
      ext y; simp only [mem_lowerContourSet_iff, mem_singleton_iff, eq_comm]
    rw [hU, hL]
    exact ⟨isClosed_singleton, isClosed_singleton⟩
  · intro x
    have hSU : strictUpperContourSet (· = · : ℝ → ℝ → Prop) x = ∅ := by
      ext y
      simp only [mem_strictUpperContourSet_iff, strictPart_iff, mem_empty_iff_false, iff_false,
        not_and]
      exact fun h hne ↦ hne h.symm
    have hSL : strictLowerContourSet (· = · : ℝ → ℝ → Prop) x = ∅ := by
      ext y
      simp only [mem_strictLowerContourSet_iff, strictPart_iff, mem_empty_iff_false, iff_false,
        not_and]
      exact fun h hne ↦ hne h.symm
    rw [hSU, hSL]
    exact ⟨isOpen_empty, isOpen_empty⟩
  · rintro ⟨a, b, hab⟩
    rcases strictPart_iff.mp hab with ⟨rfl, hne⟩
    exact hne rfl
  · rintro ⟨htot⟩
    rcases htot (0 : ℝ) 1 with h | h <;> norm_num at h

/-- Sharpness of the connectedness hypothesis in Schmeidler's theorem: on discrete `Fin 3`, there
exists a preorder with a nontrivial strict comparison $(0 < 1)$, closed weak contour sets, and open
strict contour sets that leaves element $2$ incomparable with $0$ and $1$. -/
theorem exists_disconnected_nontrivial_not_total_fin3 :
    ¬ PreconnectedSpace (Fin 3) ∧ ∃ R : Fin 3 → Fin 3 → Prop, IsPreorder (Fin 3) R ∧
      (∃ a b : Fin 3, StrictPart R a b) ∧
      (∀ x : Fin 3, IsClosed (upperContourSet R x) ∧ IsClosed (lowerContourSet R x)) ∧
      (∀ x : Fin 3, IsOpen (strictUpperContourSet R x) ∧ IsOpen (strictLowerContourSet R x)) ∧
      ¬ Std.Total R := by
  have h10_ne : (1 : Fin 3) ≠ 0 := by decide
  have hdisc : ¬ PreconnectedSpace (Fin 3) := fun _ ↦
    not_subsingleton (Fin 3) subsingleton_of_preconnected_totallyDisconnected
  let R : Fin 3 → Fin 3 → Prop := fun x y ↦ x = y ∨ (x = 0 ∧ y = 1)
  have hrefl : Std.Refl R := ⟨fun x ↦ Or.inl rfl⟩
  have htrans : IsTrans (Fin 3) R := by
    refine ⟨fun x y z hxy hyz ↦ ?_⟩
    rcases hxy with rfl | ⟨rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨h10, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd h10 h10_ne
  have hpre : IsPreorder (Fin 3) R := {}
  refine ⟨hdisc, R, hpre, ⟨0, 1, strictPart_iff.mpr ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩⟩,
    fun _ ↦ ⟨isClosed_discrete _, isClosed_discrete _⟩,
    fun _ ↦ ⟨isOpen_discrete _, isOpen_discrete _⟩, ?_⟩
  · rintro (h10 | ⟨h10, _⟩) <;> exact h10_ne h10
  · rintro ⟨htot⟩
    rcases htot 0 2 with (h02 | ⟨_, h21⟩) | (h20 | ⟨h20, _⟩) <;> omega

end Schmeidler

section LexObstruction

/-- **Debreu–Bridges–Mehta Lexicographic Obstruction**: the lexicographic linear order on
$\mathbb{R} \times_{\mathrm{lex}} \mathrm{Bool}$ admits no Richter–Peleg utility
$u : \mathbb{R} \times_{\mathrm{lex}} \mathrm{Bool} \to \mathbb{R}$. -/
theorem not_exists_isRichterPelegUtility_lex_real_bool :
    ¬ ∃ u : ℝ ×ₗ Bool → ℝ, IsRichterPelegUtility (· ≤ ·) u := by
  rintro ⟨u, hu⟩
  have hlt : ∀ r : ℝ, u (toLex (r, false)) < u (toLex (r, true)) := by
    intro r
    have hlex : toLex (r, false) < toLex (r, true) :=
      Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Bool.false_lt_true⟩)
    exact hu.lt_of_strict (lt_iff_le_not_ge.mp hlex)
  choose q hq₁ hq₂ using fun r : ℝ ↦ exists_rat_btwn (hlt r)
  have hq_mono : StrictMono q := by
    intro r₁ r₂ hr
    have hle : toLex (r₁, true) ≤ toLex (r₂, false) :=
      Prod.Lex.toLex_le_toLex.mpr (Or.inl hr)
    exact Rat.cast_lt.mp ((hq₂ r₁).trans_le ((hu.le_of_rel hle).trans (hq₁ r₂).le))
  exact not_countable_iff.mpr inferInstance hq_mono.injective.countable

/-- The lexicographic linear order on $\mathbb{R} \times_{\mathrm{lex}} \mathrm{Bool}$ admits no
Richter–Peleg multi-utility representation. -/
theorem not_exists_isRichterPelegMultiUtility_lex_real_bool :
    ¬ ∃ U : Set (ℝ ×ₗ Bool → ℝ), IsRichterPelegMultiUtility (· ≤ ·) U := by
  rintro ⟨U, hU⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · have hbad : toLex ((1 : ℝ), false) ≤ toLex ((0 : ℝ), false) :=
      (hU.isMultiUtility.rel_iff_forall_le).mpr fun _ hmem ↦ False.elim hmem
    rcases Prod.Lex.toLex_le_toLex.mp hbad with hlt | ⟨heq, _⟩ <;> linarith
  · exact not_exists_isRichterPelegUtility_lex_real_bool ⟨u, hU.isRichterPelegUtility hu⟩

/-- Separation witness on $\mathbb{R} \times_{\mathrm{lex}} \mathrm{Bool}$: the lexicographic order
is a linear preorder admitting a multi-utility representation via `Order.exists_isMultiUtility`,
yet admitting neither a Richter–Peleg utility nor a Richter–Peleg multi-utility representation. -/
theorem exists_isMultiUtility_not_exists_isRichterPelegUtility_lex_real_bool :
    (∃ U : Set (ℝ ×ₗ Bool → ℝ), IsMultiUtility (· ≤ ·) U) ∧
      (¬ ∃ u : ℝ ×ₗ Bool → ℝ, IsRichterPelegUtility (· ≤ ·) u) ∧
      (¬ ∃ U : Set (ℝ ×ₗ Bool → ℝ), IsRichterPelegMultiUtility (· ≤ ·) U) :=
  ⟨exists_isMultiUtility (· ≤ · : ℝ ×ₗ Bool → ℝ ×ₗ Bool → Prop),
    not_exists_isRichterPelegUtility_lex_real_bool,
    not_exists_isRichterPelegMultiUtility_lex_real_bool⟩

end LexObstruction

end PaperLib.Order
