/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

import Mathlib.RingTheory.Ideal.Operations

/-!
# Comaximal Graphs of Commutative Semirings and Rings

Given a commutative semiring `R`, its *comaximal graph* `SimpleGraph.comaximalGraph R`
(introduced for commutative rings by Sharma and Bhatwadekar (1995) and studied systematically by
Maimani, Salimi, Sattari, and Yassemi (2008), Wang (2008), and Moconja and Petrović (2010)) is the
simple graph with vertex set `R` in which two distinct elements `a, b : R` are adjacent if and only
if `Ideal.span {a} ⊔ Ideal.span {b} = ⊤`, equivalently `IsCoprime a b`
(`∃ u v : R, u * a + v * b = 1`). All definitions and results in this module are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `SimpleGraph.comaximalGraph`: the comaximal simple graph on a commutative semiring `R`.
* `SimpleGraph.instDecidableRelComaximalGraphAdj`: decidability of adjacency on any finite
  commutative semiring with decidable equality.
* `RingEquiv.comaximalGraphIso`: canonical graph isomorphism `comaximalGraph R ≃g comaximalGraph S`
  induced by a ring equivalence `e : R ≃+* S`.

## Main results

* `SimpleGraph.comaximalGraph_adj_iff_isCoprime`,
  `SimpleGraph.comaximalGraph_adj_iff_exists_mul_add`, `SimpleGraph.comaximalGraph_subsingleton`,
  `SimpleGraph.comaximalGraph_prod_adj`: Bézout coprimality characterizations, subsingleton
  degeneracy, and coordinatewise adjacency in binary product semirings.
* `SimpleGraph.isClique_units_comaximalGraph`, `SimpleGraph.isClique_isUnit_comaximalGraph`,
  `SimpleGraph.neighborSet_comaximalGraph_zero`, `SimpleGraph.comaximalGraph_adj_self_one_sub`,
  `SimpleGraph.comaximalGraph_adj_one_sub_of_isIdempotentElem`: clique property of units,
  neighborhood of `0`, and adjacency of complementary pairs and orthogonal idempotents.
* `SimpleGraph.comaximalGraph_eq_top_iff_isField`, `SimpleGraph.forall_comaximalGraph_adj_iff`,
  `SimpleGraph.forall_comaximalGraph_adj_iff_isUnit`,
  `SimpleGraph.degree_comaximalGraph_of_isUnit`, `SimpleGraph.degree_comaximalGraph_zero`:
  Sharma–Bhatwadekar completeness criterion, universal-vertex characterizations, and degree
  formulas for units and `0`.
* `SimpleGraph.isIndepSet_comaximalGraph_of_ne_top`,
  `SimpleGraph.not_comaximalGraph_adj_iff_exists_maximal`,
  `SimpleGraph.comaximalGraph_adj_iff_forall_isMaximal`,
  `SimpleGraph.isIndepSet_jacobson_comaximalGraph`,
  `SimpleGraph.comaximalGraph_adj_of_mem_jacobson_left`,
  `SimpleGraph.degree_comaximalGraph_of_mem_jacobson`,
  `SimpleGraph.comaximalGraph_adj_iff_isUnit_or_isUnit_of_isLocalRing`,
  `SimpleGraph.isIndepSet_nonunits_comaximalGraph`,
  `SimpleGraph.degree_comaximalGraph_of_not_isUnit_of_isLocalRing`: independent-set property of
  proper ideals, Krull maximal-ideal characterization, Jacobson-radical neighborhood and degree,
  and local-semiring decomposition.
* `RingEquiv.comaximalGraphIso_refl`, `RingEquiv.comaximalGraphIso_symm`,
  `RingEquiv.comaximalGraphIso_trans`, `RingEquiv.comaximalGraphIso_comp`: functoriality laws for
  ring-equivalence-induced graph isomorphisms.
* `ZMod.isCoprime_iff_gcd_eq_one`, `ZMod.comaximalGraph_adj_iff_gcd`,
  `ZMod.comaximalGraph_eq_top_iff`, `ZMod.degree_comaximalGraph_zero`,
  `ZMod.degree_comaximalGraph_of_coprime`: arithmetic GCD characterizations, primality
  completeness criterion, totient-degree formula, and concrete benchmarks on `ZMod 4`, `ZMod 5`,
  and `ZMod 6`.

## References

* P. K. Sharma and S. M. Bhatwadekar, *A note on graphical representation of rings*,
  J. Algebra **176** (1995), no. 1, 124–127, `doi:10.1006/jabr.1995.1236`.
* H. R. Maimani, M. Salimi, A. Sattari, and S. Yassemi, *Comaximal graph of commutative rings*,
  J. Algebra **319** (2008), no. 4, 1801–1808.
* H.-J. Wang, *Graphs associated to co-maximal ideals of commutative rings*,
  J. Algebra **320** (2008), no. 7, 2917–2933, `doi:10.1016/j.jalgebra.2008.06.020`.
* S. M. Moconja and Z. Z. Petrović, *On the structure of comaximal graphs of commutative rings
  with identity*, Bull. Aust. Math. Soc. **83** (2011), no. 1, 11–21,
  `doi:10.1017/s0004972710001875`.

## Tags

comaximal graph, coprime elements, commutative semiring, local ring, Jacobson radical, ZMod
-/

public section

namespace SimpleGraph

/-! ### 1. Definition, Coprimality Characterizations, and Decidability -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

private lemma span_singleton_sup_span_singleton_eq_top_iff {a b : R} :
    Ideal.span ({a} : Set R) ⊔ Ideal.span ({b} : Set R) = ⊤ ↔ IsCoprime a b :=
  Ideal.isCoprime_iff_sup_eq.symm.trans (Ideal.isCoprime_span_singleton_iff a b)

variable (R) in
/-- The comaximal graph of a commutative semiring `R`: two distinct elements `a, b : R` are
adjacent if and only if the principal ideals they generate are comaximal,
`Ideal.span {a} ⊔ Ideal.span {b} = ⊤`. -/
@[expose] def comaximalGraph : SimpleGraph R where
  Adj a b := a ≠ b ∧ Ideal.span ({a} : Set R) ⊔ Ideal.span ({b} : Set R) = ⊤
  symm := ⟨fun a b ⟨hne, hsup⟩ ↦
    ⟨hne.symm, (sup_comm (Ideal.span ({b} : Set R)) (Ideal.span ({a} : Set R))).trans hsup⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

variable (R) in
/-- Explicit structural unfolding of `SimpleGraph.comaximalGraph`. -/
theorem comaximalGraph_def :
    comaximalGraph R =
      { Adj := fun a b ↦ a ≠ b ∧ Ideal.span ({a} : Set R) ⊔ Ideal.span ({b} : Set R) = ⊤
        symm := ⟨fun a b ⟨hne, hsup⟩ ↦
          ⟨hne.symm,
            (sup_comm (Ideal.span ({b} : Set R)) (Ideal.span ({a} : Set R))).trans hsup⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  rfl

@[simp, grind =]
theorem comaximalGraph_adj {a b : R} :
    (comaximalGraph R).Adj a b ↔
      a ≠ b ∧ Ideal.span ({a} : Set R) ⊔ Ideal.span ({b} : Set R) = ⊤ := by
  rfl

/-- Two elements of a commutative semiring `R` are adjacent in `comaximalGraph R` if and only if
they are distinct and coprime (`IsCoprime a b`). -/
theorem comaximalGraph_adj_iff_isCoprime {a b : R} :
    (comaximalGraph R).Adj a b ↔ a ≠ b ∧ IsCoprime a b :=
  and_congr_right' span_singleton_sup_span_singleton_eq_top_iff

/-- Two elements of a commutative semiring `R` are adjacent in `comaximalGraph R` if and only if
they are distinct and satisfy a Bézout relation `u * a + v * b = 1` for some `u, v : R`. -/
theorem comaximalGraph_adj_iff_exists_mul_add {a b : R} :
    (comaximalGraph R).Adj a b ↔ a ≠ b ∧ ∃ u v : R, u * a + v * b = 1 :=
  comaximalGraph_adj_iff_isCoprime

/-- Adjacency in `comaximalGraph R` is decidable on any finite commutative semiring with
decidable equality. -/
instance instDecidableRelComaximalGraphAdj [Fintype R] [DecidableEq R] :
    DecidableRel (comaximalGraph R).Adj := fun _ _ ↦
  decidable_of_iff _ comaximalGraph_adj_iff_exists_mul_add.symm

variable (R) in
/-- On a subsingleton commutative semiring, the comaximal graph is the empty graph `⊥`. -/
theorem comaximalGraph_subsingleton [Subsingleton R] :
    comaximalGraph R = ⊥ := by
  ext a b
  simp [Subsingleton.elim a b]

/-- In a binary product of commutative semirings `R × S`, two pairs `x` and `y` are adjacent in
`comaximalGraph (R × S)` if and only if `x ≠ y` and they are coprime in each coordinate. -/
theorem comaximalGraph_prod_adj {S : Type*} [CommSemiring S] {x y : R × S} :
    (comaximalGraph (R × S)).Adj x y ↔ x ≠ y ∧ IsCoprime x.1 y.1 ∧ IsCoprime x.2 y.2 := by
  rw [comaximalGraph_adj_iff_exists_mul_add, IsCoprime, IsCoprime]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨⟨u.1, v.1, congrArg Prod.fst huv⟩, ⟨u.2, v.2, congrArg Prod.snd huv⟩⟩
  · rintro ⟨⟨u₁, v₁, h₁⟩, ⟨u₂, v₂, h₂⟩⟩
    exact ⟨(u₁, u₂), (v₁, v₂), Prod.ext h₁ h₂⟩

/-! ### 2. Units, Zero, Idempotents, Fields, Universal Vertices, and Degrees -/

/-- Any unit `a : R` is adjacent in `comaximalGraph R` to every element `b ≠ a`. -/
theorem comaximalGraph_adj_of_isUnit_left {a b : R} (ha : IsUnit a) (hab : a ≠ b) :
    (comaximalGraph R).Adj a b := by
  rw [comaximalGraph_adj, Ideal.span_singleton_eq_top.mpr ha, top_sup_eq]
  exact ⟨hab, rfl⟩

/-- Any element `a ≠ b` is adjacent in `comaximalGraph R` to a unit `b : R`. -/
theorem comaximalGraph_adj_of_isUnit_right {a b : R} (hb : IsUnit b) (hab : a ≠ b) :
    (comaximalGraph R).Adj a b :=
  (comaximalGraph_adj_of_isUnit_left hb hab.symm).symm

variable (R) in
/-- The image of `Rˣ` in `R` forms a clique in `comaximalGraph R`. -/
theorem isClique_units_comaximalGraph :
    (comaximalGraph R).IsClique (Set.range ((↑) : Rˣ → R)) := by
  rintro _ ⟨u, rfl⟩ _ ⟨_, rfl⟩ hne
  exact comaximalGraph_adj_of_isUnit_left u.isUnit hne

variable (R) in
/-- The set `{u : R | IsUnit u}` of units forms a clique in `comaximalGraph R`. -/
theorem isClique_isUnit_comaximalGraph :
    (comaximalGraph R).IsClique {u : R | IsUnit u} := by
  intro _ hu _ _ hne
  exact comaximalGraph_adj_of_isUnit_left hu hne

/-- In a nontrivial commutative semiring, `0` is adjacent to `b` in `comaximalGraph R` if and
only if `b` is a unit. -/
@[grind =]
theorem comaximalGraph_adj_zero_left [Nontrivial R] {b : R} :
    (comaximalGraph R).Adj 0 b ↔ IsUnit b := by
  rw [comaximalGraph_adj_iff_isCoprime, isCoprime_zero_left]
  exact ⟨And.right, fun hb ↦ ⟨hb.ne_zero.symm, hb⟩⟩

/-- In a nontrivial commutative semiring, `a` is adjacent to `0` in `comaximalGraph R` if and
only if `a` is a unit. -/
@[grind =]
theorem comaximalGraph_adj_zero_right [Nontrivial R] {a : R} :
    (comaximalGraph R).Adj a 0 ↔ IsUnit a := by
  rw [adj_comm, comaximalGraph_adj_zero_left]

variable (R) in
/-- In a nontrivial commutative semiring, the neighborhood of `0` in `comaximalGraph R` is
precisely the set of units `{u : R | IsUnit u}`. -/
theorem neighborSet_comaximalGraph_zero [Nontrivial R] :
    (comaximalGraph R).neighborSet 0 = {u : R | IsUnit u} := by
  ext b
  exact comaximalGraph_adj_zero_left

/-- If a commutative semiring `R` satisfies `IsField R`, its comaximal graph is complete (`⊤`). -/
theorem comaximalGraph_eq_top_of_isField (hR : IsField R) : comaximalGraph R = ⊤ := by
  ext a b
  rw [top_adj]
  refine ⟨Adj.ne, fun hab ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hab.symm
    obtain ⟨c, hc⟩ := hR.mul_inv_cancel hb
    exact comaximalGraph_adj_of_isUnit_right (isUnit_iff_exists_inv.mpr ⟨c, hc⟩) hab
  · obtain ⟨c, hc⟩ := hR.mul_inv_cancel ha
    exact comaximalGraph_adj_of_isUnit_left (isUnit_iff_exists_inv.mpr ⟨c, hc⟩) hab

/-- The comaximal graph of any semifield (in particular, any field) is the complete graph `⊤`. -/
@[simp]
theorem comaximalGraph_field (K : Type*) [Semifield K] : comaximalGraph K = ⊤ :=
  comaximalGraph_eq_top_of_isField (Semifield.toIsField K)

/-- Sharma–Bhatwadekar completeness criterion: for a nontrivial commutative semiring `R`,
`comaximalGraph R = ⊤` if and only if `IsField R`. -/
theorem comaximalGraph_eq_top_iff_isField [Nontrivial R] :
    comaximalGraph R = ⊤ ↔ IsField R := by
  refine ⟨fun htop ↦ ?_, comaximalGraph_eq_top_of_isField⟩
  refine
    { exists_pair_ne := exists_pair_ne R
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha ↦ ?_ }
  have hadj : (comaximalGraph R).Adj a 0 := by
    rw [htop, top_adj]
    exact ha
  exact isUnit_iff_exists_inv.mp (comaximalGraph_adj_zero_right.mp hadj)

/-- Universal-vertex characterization in `comaximalGraph R` for a nontrivial commutative semiring:
an element `a : R` is adjacent to every `b ≠ a` if and only if either `a` is a unit, or `a = 0`
and `R` is a semifield (`IsField R`). -/
theorem forall_comaximalGraph_adj_iff [Nontrivial R] {a : R} :
    (∀ b : R, a ≠ b → (comaximalGraph R).Adj a b) ↔ IsUnit a ∨ (a = 0 ∧ IsField R) := by
  constructor
  · intro huniv
    by_cases ha : a = 0
    · right
      refine ⟨ha, ?_⟩
      refine
        { exists_pair_ne := exists_pair_ne R
          mul_comm := mul_comm
          mul_inv_cancel := fun {b} hb ↦ ?_ }
      have hadj : (comaximalGraph R).Adj 0 b := ha ▸ huniv b (ha.trans_ne hb.symm)
      exact isUnit_iff_exists_inv.mp (comaximalGraph_adj_zero_left.mp hadj)
    · left
      exact comaximalGraph_adj_zero_right.mp (huniv 0 ha)
  · rintro (hu | ⟨rfl, hF⟩) b hab
    · exact comaximalGraph_adj_of_isUnit_left hu hab
    · rw [comaximalGraph_eq_top_of_isField hF, top_adj]
      exact hab

/-- In a nontrivial commutative semiring that is not a semifield (`¬ IsField R`), the universal
vertices of `comaximalGraph R` are precisely the units of `R`. -/
theorem forall_comaximalGraph_adj_iff_isUnit [Nontrivial R] {a : R} (hR : ¬ IsField R) :
    (∀ b : R, a ≠ b → (comaximalGraph R).Adj a b) ↔ IsUnit a := by
  rw [forall_comaximalGraph_adj_iff]
  exact ⟨fun h ↦ h.resolve_right fun ⟨_, hF⟩ ↦ hR hF, Or.inl⟩

/-- On a finite commutative semiring with decidable equality, the neighbor finset of a unit `u`
in `comaximalGraph R` is `{u}ᶜ`. -/
theorem neighborFinset_comaximalGraph_of_isUnit [Fintype R] [DecidableEq R] {u : R}
    [Fintype ((comaximalGraph R).neighborSet u)] (hu : IsUnit u) :
    (comaximalGraph R).neighborFinset u = {u}ᶜ := by
  ext x
  simp only [mem_neighborFinset, Finset.mem_compl, Finset.mem_singleton]
  exact ⟨fun h ↦ h.ne.symm, fun hx ↦ comaximalGraph_adj_of_isUnit_left hu (Ne.symm hx)⟩

/-- Every unit `u : R` in a finite commutative semiring has degree `Fintype.card R - 1` in
`comaximalGraph R`. -/
theorem degree_comaximalGraph_of_isUnit [Fintype R] {u : R}
    [Fintype ((comaximalGraph R).neighborSet u)] (hu : IsUnit u) :
    (comaximalGraph R).degree u = Fintype.card R - 1 := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_comaximalGraph_of_isUnit hu,
    Finset.card_compl, Finset.card_singleton]

/-- The multiplicative identity `1 : R` in a finite commutative semiring has degree
`Fintype.card R - 1` in `comaximalGraph R`. -/
theorem degree_comaximalGraph_one [Fintype R] [Fintype ((comaximalGraph R).neighborSet 1)] :
    (comaximalGraph R).degree (1 : R) = Fintype.card R - 1 :=
  degree_comaximalGraph_of_isUnit isUnit_one

private noncomputable def unitsEquivSetOfIsUnit (M : Type*) [Monoid M] :
    Mˣ ≃ {u : M // IsUnit u} where
  toFun u := ⟨u, u.isUnit⟩
  invFun u := u.2.unit
  left_inv u := Units.ext (IsUnit.unit_spec u.isUnit)
  right_inv u := Subtype.ext (IsUnit.unit_spec u.2)

private lemma degree_comaximalGraph_eq_card_units [Fintype Rˣ] {x : R}
    [Fintype ((comaximalGraph R).neighborSet x)]
    (hadj : ∀ y, (comaximalGraph R).Adj x y ↔ IsUnit y) :
    (comaximalGraph R).degree x = Fintype.card Rˣ := by
  classical
  rw [← card_neighborSet_eq_degree]
  exact Fintype.card_congr
    ((Equiv.subtypeEquivRight hadj).trans (unitsEquivSetOfIsUnit R).symm)

/-- In a nontrivial commutative semiring with finitely many units, the degree of `0` in
`comaximalGraph R` equals `Fintype.card Rˣ`. -/
theorem degree_comaximalGraph_zero [Nontrivial R] [Fintype Rˣ]
    [Fintype ((comaximalGraph R).neighborSet 0)] :
    (comaximalGraph R).degree (0 : R) = Fintype.card Rˣ :=
  degree_comaximalGraph_eq_card_units fun _ ↦ comaximalGraph_adj_zero_left

/-! ### 3. Proper Ideals, Maximal Ideals, and Local Semirings -/

/-- Two elements belonging to a common proper ideal `I ≠ ⊤` are not adjacent in
`comaximalGraph R`. -/
theorem not_comaximalGraph_adj_of_mem_ideal {I : Ideal R} (hI : I ≠ ⊤) {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) : ¬ (comaximalGraph R).Adj a b := by
  rintro ⟨_, htop⟩
  apply hI
  rw [← top_le_iff, ← htop]
  exact sup_le ((Ideal.span_singleton_le_iff_mem I).mpr ha)
    ((Ideal.span_singleton_le_iff_mem I).mpr hb)

/-- Every proper ideal `I ≠ ⊤` of `R` is an independent set in `comaximalGraph R`. -/
theorem isIndepSet_comaximalGraph_of_ne_top {I : Ideal R} (hI : I ≠ ⊤) :
    (comaximalGraph R).IsIndepSet (I : Set R) := fun _ ha _ hb _ ↦
  not_comaximalGraph_adj_of_mem_ideal hI ha hb

/-- Two distinct elements `a ≠ b` of `R` are non-adjacent in `comaximalGraph R` if and only if
they lie in a common maximal ideal of `R`. -/
theorem not_comaximalGraph_adj_iff_exists_maximal {a b : R} (hab : a ≠ b) :
    ¬ (comaximalGraph R).Adj a b ↔ ∃ M : Ideal R, M.IsMaximal ∧ a ∈ M ∧ b ∈ M := by
  rw [comaximalGraph_adj, not_and]
  exact ⟨fun h ↦ by
    simpa only [sup_le_iff, Ideal.span_singleton_le_iff_mem, and_assoc] using
      Ideal.ne_top_iff_exists_maximal.mp (h hab),
    fun ⟨M, hM, ha, hb⟩ _ ↦ Ideal.ne_top_iff_exists_maximal.mpr
      ⟨M, hM, sup_le ((Ideal.span_singleton_le_iff_mem M).mpr ha)
        ((Ideal.span_singleton_le_iff_mem M).mpr hb)⟩⟩

/-- Maximal-ideal characterization of adjacency in `comaximalGraph R`: `a` and `b` are adjacent
if and only if `a ≠ b` and no maximal ideal of `R` contains both `a` and `b`. -/
theorem comaximalGraph_adj_iff_forall_isMaximal {a b : R} :
    (comaximalGraph R).Adj a b ↔ a ≠ b ∧ ∀ M : Ideal R, M.IsMaximal → a ∉ M ∨ b ∉ M := by
  by_cases hab : a = b
  · simp [hab]
  · rw [← not_iff_not, not_comaximalGraph_adj_iff_exists_maximal hab]
    push Not
    simp [hab]

/-- In a local commutative semiring `R`, two elements `a` and `b` are adjacent in
`comaximalGraph R` if and only if `a ≠ b` and at least one of `a` or `b` is a unit. -/
theorem comaximalGraph_adj_iff_isUnit_or_isUnit_of_isLocalRing [IsLocalRing R] {a b : R} :
    (comaximalGraph R).Adj a b ↔ a ≠ b ∧ (IsUnit a ∨ IsUnit b) := by
  refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, ?_⟩
  · by_contra hnu
    push Not at hnu
    exact not_comaximalGraph_adj_of_mem_ideal
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((IsLocalRing.mem_maximalIdeal a).mpr hnu.1)
      ((IsLocalRing.mem_maximalIdeal b).mpr hnu.2) hadj
  · rintro ⟨hab, ha | hb⟩
    · exact comaximalGraph_adj_of_isUnit_left ha hab
    · exact comaximalGraph_adj_of_isUnit_right hb hab

variable (R) in
/-- In a local commutative semiring `R`, the set `{x : R | ¬ IsUnit x}` of non-units (its unique
maximal ideal) is an independent set in `comaximalGraph R`. -/
theorem isIndepSet_nonunits_comaximalGraph [IsLocalRing R] :
    (comaximalGraph R).IsIndepSet {x : R | ¬ IsUnit x} :=
  isIndepSet_comaximalGraph_of_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top

/-- In a local commutative semiring `R`, a non-unit `x` is adjacent to `y` in `comaximalGraph R`
if and only if `y` is a unit. -/
theorem comaximalGraph_adj_of_not_isUnit_of_isLocalRing [IsLocalRing R] {x y : R}
    (hx : ¬ IsUnit x) : (comaximalGraph R).Adj x y ↔ IsUnit y := by
  rw [comaximalGraph_adj_iff_isUnit_or_isUnit_of_isLocalRing]
  refine ⟨fun ⟨_, h⟩ ↦ h.resolve_left hx, fun hy ↦ ⟨?_, Or.inr hy⟩⟩
  rintro rfl
  exact hx hy

/-- In a local commutative semiring `R` with finitely many units, every non-unit `x : R` has
degree `Fintype.card Rˣ` in `comaximalGraph R`. -/
theorem degree_comaximalGraph_of_not_isUnit_of_isLocalRing [IsLocalRing R] [Fintype Rˣ] {x : R}
    [Fintype ((comaximalGraph R).neighborSet x)] (hx : ¬ IsUnit x) :
    (comaximalGraph R).degree x = Fintype.card Rˣ :=
  degree_comaximalGraph_eq_card_units fun _ ↦ comaximalGraph_adj_of_not_isUnit_of_isLocalRing hx

end CommSemiring

/-! ### 4. Commutative-Ring Idempotents and Jacobson Radical -/

section CommRing

variable {R : Type*} [CommRing R]

/-- For any element `a : R` of a commutative ring with `a ≠ 1 - a`, the pair `a` and `1 - a` is
adjacent in `comaximalGraph R`. -/
theorem comaximalGraph_adj_self_one_sub {a : R} (ha : a ≠ 1 - a) :
    (comaximalGraph R).Adj a (1 - a) :=
  comaximalGraph_adj_iff_exists_mul_add.mpr ⟨ha, 1, 1, by ring⟩

/-- In any nontrivial commutative ring `R`, every idempotent `e : R` (`e * e = e`) is distinct
from and adjacent to its orthogonal idempotent `1 - e` in `comaximalGraph R`. -/
theorem comaximalGraph_adj_one_sub_of_isIdempotentElem [Nontrivial R] {e : R}
    (he : IsIdempotentElem e) : (comaximalGraph R).Adj e (1 - e) := by
  refine comaximalGraph_adj_self_one_sub fun h ↦ ?_
  have he0 : e = 0 := by
    calc
      e = e * e := he.eq.symm
      _ = e * (1 - e) := by nth_rw 2 [h]
      _ = e - e * e := by ring
      _ = 0 := by rw [he.eq, sub_self]
  rw [he0, sub_zero] at h
  exact zero_ne_one h

variable (R) in
/-- In a nontrivial commutative ring `R`, the Jacobson radical `Ring.jacobson R` is an
independent set in `comaximalGraph R`. -/
theorem isIndepSet_jacobson_comaximalGraph [Nontrivial R] :
    (comaximalGraph R).IsIndepSet (Ring.jacobson R : Set R) := by
  have hne : Ring.jacobson R ≠ ⊤ := by
    rw [← Ideal.jacobson_bot, Ne, Ideal.jacobson_eq_top_iff]
    exact bot_ne_top
  exact isIndepSet_comaximalGraph_of_ne_top hne

/-- Maimani–Salimi–Sattari–Yassemi Jacobson-radical adjacency: in a nontrivial commutative ring
`R`, an element `j ∈ Ring.jacobson R` is adjacent to `b` in `comaximalGraph R` if and only if
`b` is a unit. -/
theorem comaximalGraph_adj_of_mem_jacobson_left [Nontrivial R] {j b : R}
    (hj : j ∈ Ring.jacobson R) : (comaximalGraph R).Adj j b ↔ IsUnit b := by
  have hj_max : ∀ M : Ideal R, M.IsMaximal → j ∈ M := by
    intro M hM
    rw [← Ideal.jacobson_bot] at hj
    exact Ideal.mem_sInf.mp hj ⟨bot_le, hM⟩
  constructor
  · intro hadj
    rw [← Ideal.span_singleton_eq_top]
    by_contra hb_top
    obtain ⟨M, hM, hbM⟩ := Ideal.exists_le_maximal _ hb_top
    exact not_comaximalGraph_adj_of_mem_ideal hM.ne_top (hj_max M hM)
      ((Ideal.span_singleton_le_iff_mem M).mp hbM) hadj
  · intro hb
    refine comaximalGraph_adj_of_isUnit_right hb ?_
    rintro rfl
    obtain ⟨M, hM⟩ := Ideal.exists_maximal R
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M (hj_max M hM) hb)

/-- Symmetric form of `comaximalGraph_adj_of_mem_jacobson_left`: for `j ∈ Ring.jacobson R` in a
nontrivial commutative ring `R`, `a` is adjacent to `j` if and only if `a` is a unit. -/
theorem comaximalGraph_adj_of_mem_jacobson_right [Nontrivial R] {a j : R}
    (hj : j ∈ Ring.jacobson R) : (comaximalGraph R).Adj a j ↔ IsUnit a := by
  rw [adj_comm, comaximalGraph_adj_of_mem_jacobson_left hj]

/-- In a nontrivial commutative ring `R` with finitely many units, every element
`j ∈ Ring.jacobson R` has degree `Fintype.card Rˣ` in `comaximalGraph R`. -/
theorem degree_comaximalGraph_of_mem_jacobson [Nontrivial R] [Fintype Rˣ] {j : R}
    [Fintype ((comaximalGraph R).neighborSet j)] (hj : j ∈ Ring.jacobson R) :
    (comaximalGraph R).degree j = Fintype.card Rˣ :=
  degree_comaximalGraph_eq_card_units fun _ ↦ comaximalGraph_adj_of_mem_jacobson_left hj

end CommRing

end SimpleGraph

/-! ### 5. Functoriality under `RingEquiv` -/

namespace RingEquiv

open SimpleGraph

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]

/-- A ring equivalence `e : R ≃+* S` between commutative semirings induces a canonical graph
isomorphism `SimpleGraph.comaximalGraph R ≃g SimpleGraph.comaximalGraph S`. -/
@[expose] def comaximalGraphIso (e : R ≃+* S) : comaximalGraph R ≃g comaximalGraph S where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    change (comaximalGraph S).Adj (e a) (e b) ↔ (comaximalGraph R).Adj a b
    rw [comaximalGraph_adj_iff_isCoprime, comaximalGraph_adj_iff_isCoprime, e.injective.ne_iff]
    exact and_congr_right'
      ⟨fun (h : IsCoprime (e a) (e b)) ↦ by simpa using h.map e.symm.toRingHom,
        fun (h : IsCoprime a b) ↦ h.map e.toRingHom⟩

/-- The underlying equivalence of `e.comaximalGraphIso` is `e.toEquiv`. -/
theorem comaximalGraphIso_def (e : R ≃+* S) :
    e.comaximalGraphIso.toEquiv = e.toEquiv := by
  rfl

@[simp, grind =]
theorem comaximalGraphIso_apply (e : R ≃+* S) (x : R) :
    e.comaximalGraphIso x = e x := by
  rfl

@[simp, grind =]
theorem comaximalGraphIso_symm_apply (e : R ≃+* S) (y : S) :
    e.comaximalGraphIso.symm y = e.symm y := by
  rfl

@[simp]
theorem comaximalGraphIso_refl :
    (RingEquiv.refl R).comaximalGraphIso = SimpleGraph.Iso.refl := by
  ext x
  rfl

/-- Compatibility of `RingEquiv.comaximalGraphIso` with inverse ring equivalences. -/
theorem comaximalGraphIso_symm (e : R ≃+* S) :
    e.comaximalGraphIso.symm = e.symm.comaximalGraphIso := by
  ext y
  rfl

/-- Compatibility of `RingEquiv.comaximalGraphIso` with relational composition `RelIso.trans`. -/
theorem comaximalGraphIso_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    (e₁.trans e₂).comaximalGraphIso = e₁.comaximalGraphIso.trans e₂.comaximalGraphIso := by
  ext x
  rfl

/-- Compatibility of `RingEquiv.comaximalGraphIso` with graph-isomorphism composition
`SimpleGraph.Iso.comp`. -/
theorem comaximalGraphIso_comp (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    (e₁.trans e₂).comaximalGraphIso = e₂.comaximalGraphIso.comp e₁.comaximalGraphIso := by
  ext x
  rfl

end RingEquiv

/-! ### 6. Coprimality, Completeness, Degrees, and Witnesses in `ZMod n` -/

namespace ZMod

open SimpleGraph

private lemma gcd_gcd_eq_gcd_gcd_right (x y n : ℕ) :
    Nat.gcd (Nat.gcd x n) (Nat.gcd y n) = Nat.gcd (Nat.gcd x y) n := by
  calc
    Nat.gcd (Nat.gcd x n) (Nat.gcd y n) = Nat.gcd x (Nat.gcd n (Nat.gcd y n)) :=
      Nat.gcd_assoc x n (Nat.gcd y n)
    _ = Nat.gcd x (Nat.gcd (Nat.gcd y n) n) := by rw [Nat.gcd_comm n (Nat.gcd y n)]
    _ = Nat.gcd x (Nat.gcd y (Nat.gcd n n)) := by rw [Nat.gcd_assoc y n n]
    _ = Nat.gcd x (Nat.gcd y n) := by rw [Nat.gcd_self]
    _ = Nat.gcd (Nat.gcd x y) n := (Nat.gcd_assoc x y n).symm

/-- Two elements `a, b : ZMod n` (`n ≠ 0`) are coprime in `ZMod n` if and only if
`Nat.gcd (Nat.gcd a.val b.val) n = 1`. -/
theorem isCoprime_iff_gcd_eq_one {n : ℕ} [NeZero n] {a b : ZMod n} :
    IsCoprime a b ↔ Nat.gcd (Nat.gcd a.val b.val) n = 1 := by
  set g := Nat.gcd a.val b.val
  set d := Nat.gcd g n
  constructor
  · -- Step 1: reduce along `ZMod n →+* ZMod d` to force `ZMod d` to be trivial (`d = 1`).
    intro hcop
    have hdn : d ∣ n := Nat.gcd_dvd_right g n
    have hdg : d ∣ g := Nat.gcd_dvd_left g n
    have hda : d ∣ a.val := hdg.trans (Nat.gcd_dvd_left a.val b.val)
    have hdb : d ∣ b.val := hdg.trans (Nat.gcd_dvd_right a.val b.val)
    let φ : ZMod n →+* ZMod d := ZMod.castHom hdn (ZMod d)
    have hφa : φ a = 0 := by
      rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hda
    have hφb : φ b = 0 := by
      rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hdb
    have h0 : IsCoprime (0 : ZMod d) 0 := by
      simpa [hφa, hφb] using hcop.map φ
    have hd_ne_zero : d ≠ 0 := Nat.gcd_ne_zero_right (NeZero.ne n)
    by_contra hd1
    have hd2 : 1 < d := by omega
    have : Fact (1 < d) := ⟨hd2⟩
    exact not_isCoprime_zero_zero h0
  · -- Step 2: lift the integer Bézout relation for `g` and invert `g` in `ZMod n`.
    intro hd
    have hcop_gn : Nat.Coprime g n := hd
    have hu : IsUnit (g : ZMod n) := (ZMod.isUnit_iff_coprime g n).mpr hcop_gn
    obtain ⟨w, hw⟩ := hu
    have hbez_int : (g : ℤ) = a.val * Nat.gcdA a.val b.val + b.val * Nat.gcdB a.val b.val :=
      Nat.gcd_eq_gcd_ab a.val b.val
    have hbez : (g : ZMod n) = (Nat.gcdA a.val b.val : ZMod n) * a +
        (Nat.gcdB a.val b.val : ZMod n) * b := by
      have hcast := congrArg (Int.cast : ℤ → ZMod n) hbez_int
      push_cast at hcast
      rw [ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val b, mul_comm a, mul_comm b] at hcast
      exact hcast
    refine ⟨↑w⁻¹ * (Nat.gcdA a.val b.val : ZMod n), ↑w⁻¹ * (Nat.gcdB a.val b.val : ZMod n), ?_⟩
    calc
      ↑w⁻¹ * (Nat.gcdA a.val b.val : ZMod n) * a +
          ↑w⁻¹ * (Nat.gcdB a.val b.val : ZMod n) * b =
          ↑w⁻¹ * ((Nat.gcdA a.val b.val : ZMod n) * a +
            (Nat.gcdB a.val b.val : ZMod n) * b) := by ring
      _ = ↑w⁻¹ * (g : ZMod n) := by rw [← hbez]
      _ = ↑w⁻¹ * ↑w := by rw [hw]
      _ = 1 := w.inv_val

/-- Two elements `a, b : ZMod n` (`n ≠ 0`) are coprime in `ZMod n` if and only if
`Nat.gcd a.val n` and `Nat.gcd b.val n` are coprime natural numbers. -/
theorem isCoprime_iff_coprime_gcd {n : ℕ} [NeZero n] {a b : ZMod n} :
    IsCoprime a b ↔ Nat.Coprime (Nat.gcd a.val n) (Nat.gcd b.val n) := by
  rw [Nat.Coprime, gcd_gcd_eq_gcd_gcd_right, isCoprime_iff_gcd_eq_one]

/-- Adjacency in `SimpleGraph.comaximalGraph (ZMod n)` (`n ≠ 0`) characterized by
`Nat.gcd (Nat.gcd a.val b.val) n = 1`. -/
theorem comaximalGraph_adj_iff_gcd_eq_one {n : ℕ} [NeZero n] {a b : ZMod n} :
    (comaximalGraph (ZMod n)).Adj a b ↔ a ≠ b ∧ Nat.gcd (Nat.gcd a.val b.val) n = 1 :=
  comaximalGraph_adj_iff_isCoprime.trans (and_congr_right' isCoprime_iff_gcd_eq_one)

/-- Adjacency in `SimpleGraph.comaximalGraph (ZMod n)` (`n ≠ 0`) characterized by coprimality of
`Nat.gcd a.val n` and `Nat.gcd b.val n`. -/
theorem comaximalGraph_adj_iff_gcd {n : ℕ} [NeZero n] {a b : ZMod n} :
    (comaximalGraph (ZMod n)).Adj a b ↔
      a ≠ b ∧ Nat.Coprime (Nat.gcd a.val n) (Nat.gcd b.val n) :=
  comaximalGraph_adj_iff_isCoprime.trans (and_congr_right' isCoprime_iff_coprime_gcd)

/-- For `n ≥ 2`, `comaximalGraph (ZMod n)` is complete (`⊤`) if and only if `n` is prime. -/
theorem comaximalGraph_eq_top_iff {n : ℕ} (hn : 2 ≤ n) :
    comaximalGraph (ZMod n) = ⊤ ↔ n.Prime := by
  have : Fact (1 < n) := ⟨hn⟩
  rw [comaximalGraph_eq_top_iff_isField]
  refine ⟨fun hF ↦ ?_, fun hp ↦ ?_⟩
  · by_contra hnp
    obtain ⟨m, hmn, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 hn hnp
    have hm_ne_zero : (m : ZMod n) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hmlt
    obtain ⟨b, hb⟩ := hF.mul_inv_cancel hm_ne_zero
    have hu : IsUnit (m : ZMod n) := isUnit_iff_exists_inv.mpr ⟨b, hb⟩
    have hcop : Nat.Coprime m n := (ZMod.isUnit_iff_coprime m n).mp hu
    have hm1 : m = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hmn
    omega
  · refine
      { exists_pair_ne := exists_pair_ne (ZMod n)
        mul_comm := mul_comm
        mul_inv_cancel := fun {a} ha ↦ ?_ }
    have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h0 ↦ ha ((ZMod.val_eq_zero a).mp h0)
    have hndvd : ¬ n ∣ a.val := Nat.not_dvd_of_pos_of_lt hpos (ZMod.val_lt a)
    have hcop : Nat.Coprime a.val n := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hu : IsUnit a := by
      rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
      exact hcop
    exact isUnit_iff_exists_inv.mp hu

/-- For `n ≥ 2`, the vertex `0 : ZMod n` has degree `Nat.totient n` in
`comaximalGraph (ZMod n)`. -/
theorem degree_comaximalGraph_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (comaximalGraph (ZMod n)).degree (0 : ZMod n) = Nat.totient n := by
  have : Fact (1 < n) := ⟨hn⟩
  rw [SimpleGraph.degree_comaximalGraph_zero, ZMod.card_units_eq_totient]

/-- For `n ≠ 0`, any element `a : ZMod n` with `Nat.Coprime a.val n` has degree `n - 1` in
`comaximalGraph (ZMod n)`. -/
theorem degree_comaximalGraph_of_coprime {n : ℕ} [NeZero n] {a : ZMod n}
    (ha : Nat.Coprime a.val n) :
    (comaximalGraph (ZMod n)).degree a = n - 1 := by
  have hu : IsUnit a := by
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
    exact ha
  rw [SimpleGraph.degree_comaximalGraph_of_isUnit hu, ZMod.card]

/-- Over the prime field `ZMod 5`, the comaximal graph is the complete graph `⊤`. -/
theorem comaximalGraph_five_eq_top : comaximalGraph (ZMod 5) = ⊤ :=
  (comaximalGraph_eq_top_iff (by decide)).mpr (by decide)

/-- Over the local non-field ring `ZMod 4`, the comaximal graph is not complete (`≠ ⊤`). -/
theorem comaximalGraph_four_ne_top : comaximalGraph (ZMod 4) ≠ ⊤ := by
  rw [Ne, comaximalGraph_eq_top_iff (by decide)]
  decide

/-- Concrete structural witness on the finite local ring `ZMod 4`: `0` and `2` are non-adjacent
and each have degree `2`, while the units `1` and `3` are adjacent and have degree `3`. -/
theorem comaximalGraph_four_witness :
    ¬ (comaximalGraph (ZMod 4)).Adj 0 2 ∧
      (comaximalGraph (ZMod 4)).Adj 1 2 ∧
      (comaximalGraph (ZMod 4)).Adj 1 3 ∧
      (comaximalGraph (ZMod 4)).degree (0 : ZMod 4) = 2 ∧
      (comaximalGraph (ZMod 4)).degree (2 : ZMod 4) = 2 ∧
      (comaximalGraph (ZMod 4)).degree (1 : ZMod 4) = 3 := by
  decide

/-- In the non-local ring `ZMod 6`, the two non-units `2` and `3` are adjacent in
`comaximalGraph (ZMod 6)`. -/
theorem comaximalGraph_six_adj_two_three : (comaximalGraph (ZMod 6)).Adj 2 3 := by
  decide

/-- In `ZMod 6`, the two non-units `2` and `4` lie in the common maximal ideal generated by `2`
and are therefore non-adjacent in `comaximalGraph (ZMod 6)`. -/
theorem comaximalGraph_six_not_adj_two_four : ¬ (comaximalGraph (ZMod 6)).Adj 2 4 := by
  decide

/-- Concrete structural witness on the non-local ring `ZMod 6` demonstrating sharpness of
`isIndepSet_nonunits_comaximalGraph`: `2` and `3` are both non-units yet are adjacent in
`comaximalGraph (ZMod 6)`, whereas `(2, 4)` and `(0, 3)` are non-adjacent. -/
theorem comaximalGraph_six_witness :
    ¬ IsUnit (2 : ZMod 6) ∧
      ¬ IsUnit (3 : ZMod 6) ∧
      (comaximalGraph (ZMod 6)).Adj 2 3 ∧
      (comaximalGraph (ZMod 6)).Adj 3 4 ∧
      ¬ (comaximalGraph (ZMod 6)).Adj 2 4 ∧
      ¬ (comaximalGraph (ZMod 6)).Adj 0 3 ∧
      (comaximalGraph (ZMod 6)).degree (0 : ZMod 6) = 2 ∧
      (comaximalGraph (ZMod 6)).degree (1 : ZMod 6) = 5 := by
  decide

end ZMod
