/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.FunctionField.Density.Haar

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree

/-!
# Natural Density and Micheli's Local-to-Global Principle over Global Function Fields

This module formalizes natural density over holomorphy rings `holomorphyRing S` of global function
fields `F / k` along `divisorsSupportedOutside S`, proves the finite-place cylinder density formula
for boundary-null sets, and establishes Micheli's local-to-global principle for infinite families
of local conditions, including convergence of local Haar measures and construction of the induced
purely atomic probability measure on `Set (Place k F)` under standard Lean axioms; no exactness
assumption is imposed on `k`.

## Main definitions

* `PaperLib.FunctionFieldDensity.placesOfDegreeGe`,
  `PaperLib.FunctionFieldDensity.divisorsSupportedOutside`,
  `PaperLib.FunctionFieldDensity.riemannRochToHolomorphy`,
  `PaperLib.FunctionFieldDensity.riemannRochTupleToHolomorphy`,
  `PaperLib.FunctionFieldDensity.boxDensityRatio`, `PaperLib.FunctionFieldDensity.upperDensity`,
  `PaperLib.FunctionFieldDensity.lowerDensity`, `PaperLib.FunctionFieldDensity.HasNaturalDensity`,
  `PaperLib.FunctionFieldDensity.naturalDensity`, `PaperLib.FunctionFieldDensity.localMemAt`,
  `PaperLib.FunctionFieldDensity.localFamilySet`, `PaperLib.FunctionFieldDensity.localTailSet`,
  `PaperLib.FunctionFieldDensity.localHitMap`, `PaperLib.FunctionFieldDensity.micheliAtomWeight`,
  `PaperLib.FunctionFieldDensity.micheliMeasure`.

## Main results

* `PaperLib.FunctionFieldDensity.tendsto_degree_atTop_divisorsSupportedOutside`,
  `PaperLib.FunctionFieldDensity.hasNaturalDensity_finite_inter`,
  `PaperLib.FunctionFieldDensity.hasNaturalDensity_finite_signature`,
  `PaperLib.FunctionFieldDensity.hasNaturalDensity_finite_union`,
  `PaperLib.FunctionFieldDensity.micheli_summable_measure`,
  `PaperLib.FunctionFieldDensity.micheli_multipliable_one_sub`,
  `PaperLib.FunctionFieldDensity.micheli_hasNaturalDensity_singleton_finset`,
  `PaperLib.FunctionFieldDensity.micheli_hasNaturalDensity_infinite_eq_zero`,
  `PaperLib.FunctionFieldDensity.micheli_hasSum_atomWeight`,
  `PaperLib.FunctionFieldDensity.micheli_tsum_atomWeight_eq_one`,
  `PaperLib.FunctionFieldDensity.micheli_hasNaturalDensity_preimage`,
  `PaperLib.FunctionFieldDensity.isProbabilityMeasure_micheliMeasure`,
  `PaperLib.FunctionFieldDensity.micheliMeasure_apply`,
  `PaperLib.FunctionFieldDensity.micheliMeasure_infinite_eq_zero`,
  `PaperLib.FunctionFieldDensity.micheliMeasure_singleton_finset`.

## References

* M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer, 2002,
  DOI `10.1007/978-1-4757-6046-0`, ISBN `978-1-4419-2954-9`.
* G. D. Villa Salvador, *Topics in the Theory of Algebraic Function Fields*, Birkhäuser, 2006,
  DOI `10.1007/0-8176-4515-2`, ISBN `978-0-8176-4480-2`.
* T. Ekedahl, *An Infinite Version of the Chinese Remainder Theorem*,
  Comment. Math. Univ. St. Paul. (1991).
* B. Poonen, *Squarefree values of multivariable polynomials*, Duke Math. J. 118 (2003), 353-373,
  DOI `10.1215/s0012-7094-03-11826-8`.
-/

open Filter MeasureTheory Set Topology TauCeti
open scoped ENNReal BigOperators

namespace PaperLib.FunctionFieldDensity

public section

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Part 1: Divisor sets, directed net, Riemann–Roch boxes, and natural density -/

section NaturalDensity

/-- The high-degree tail `S_t = {P ∈ S | t ≤ P.degree}` of a set of places `S`. -/
def placesOfDegreeGe (S : Set (Place k F)) (t : ℕ) : Set (Place k F) := {P ∈ S | t ≤ P.degree}

/-- Unfolding lemma for `placesOfDegreeGe`. -/
theorem placesOfDegreeGe_def (S : Set (Place k F)) (t : ℕ) :
    placesOfDegreeGe S t = {P ∈ S | t ≤ P.degree} := by rfl

@[simp]
theorem mem_placesOfDegreeGe_iff {S : Set (Place k F)} {t : ℕ} {P : Place k F} :
    P ∈ placesOfDegreeGe S t ↔ P ∈ S ∧ t ≤ P.degree := by rfl

/-- Every place in `placesOfDegreeGe S t` belongs to `S`. -/
theorem placesOfDegreeGe_subset (S : Set (Place k F)) (t : ℕ) :
    placesOfDegreeGe S t ⊆ S := fun _ h ↦ h.1

@[simp]
theorem placesOfDegreeGe_zero (S : Set (Place k F)) : placesOfDegreeGe S 0 = S := by ext P; simp

/-- `placesOfDegreeGe S` decreases as the degree threshold increases. -/
theorem placesOfDegreeGe_antitone (S : Set (Place k F)) :
    Antitone (placesOfDegreeGe S) := fun _ _ hle _ hP ↦ ⟨hP.1, hle.trans hP.2⟩

/-- Over a finite constant field, only finitely many places in `S` have degree `< t`. -/
theorem finite_diff_placesOfDegreeGe [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (t : ℕ) : (S \ placesOfDegreeGe S t).Finite := by
  refine (Place.finite_setOf_degree_le hF t).subset fun P hP ↦ ?_
  simp only [Set.mem_sdiff, mem_placesOfDegreeGe_iff, not_and, not_le] at hP
  exact (hP.2 hP.1).le

/-- The set `Place k F` of places of a global function field over `k` is countable. -/
theorem countable_place [Finite k] (hF : IsFunctionField k F) : Countable (Place k F) := by
  rw [← Set.countable_univ_iff]
  have huniv : (Set.univ : Set (Place k F)) = ⋃ r : ℕ, {P : Place k F | P.degree ≤ r} := by
    ext P; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨P.degree, le_rfl⟩
  rw [huniv]; exact Set.countable_iUnion fun r ↦ (Place.finite_setOf_degree_le hF r).countable

/-- The set `𝒟_S` of effective divisors of `F / k` whose support is disjoint from `S`. -/
def divisorsSupportedOutside (S : Set (Place k F)) : Set (Divisor k F) :=
  {D | 0 ≤ D ∧ (D.support : Set (Place k F)) ⊆ Sᶜ}

/-- Unfolding lemma for `divisorsSupportedOutside`. -/
theorem divisorsSupportedOutside_def (S : Set (Place k F)) :
    divisorsSupportedOutside S = {D | 0 ≤ D ∧ (D.support : Set (Place k F)) ⊆ Sᶜ} := by rfl

@[simp]
theorem mem_divisorsSupportedOutside_iff {S : Set (Place k F)} {D : Divisor k F} :
    D ∈ divisorsSupportedOutside S ↔ 0 ≤ D ∧ (D.support : Set (Place k F)) ⊆ Sᶜ := by rfl

/-- The zero divisor belongs to `divisorsSupportedOutside S`. -/
theorem zero_mem_divisorsSupportedOutside (S : Set (Place k F)) :
    (0 : Divisor k F) ∈ divisorsSupportedOutside S := ⟨le_rfl, by simp⟩

/-- `divisorsSupportedOutside S` is closed under componentwise supremum `⊔`. -/
theorem sup_mem_divisorsSupportedOutside {S : Set (Place k F)} {D₁ D₂ : Divisor k F}
    (h₁ : D₁ ∈ divisorsSupportedOutside S) (h₂ : D₂ ∈ divisorsSupportedOutside S) :
    D₁ ⊔ D₂ ∈ divisorsSupportedOutside S := by
  refine ⟨h₁.1.trans le_sup_left, fun P hP ↦ ?_⟩
  have hne := AlgebraicGeometry.WeilDivisor.mem_support_iff.mp hP
  rw [AlgebraicGeometry.WeilDivisor.coeff_sup] at hne
  by_cases hD₁ : AlgebraicGeometry.WeilDivisor.coeff D₁ P = 0
  · exact h₂.2 (AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr fun h0 ↦ hne (by simp [hD₁, h0]))
  · exact h₁.2 (AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr hD₁)

/-- `divisorsSupportedOutside S` is closed under divisor addition. -/
theorem add_mem_divisorsSupportedOutside {S : Set (Place k F)} {D₁ D₂ : Divisor k F}
    (h₁ : D₁ ∈ divisorsSupportedOutside S) (h₂ : D₂ ∈ divisorsSupportedOutside S) :
    D₁ + D₂ ∈ divisorsSupportedOutside S := by
  classical
  refine ⟨add_nonneg h₁.1 h₂.1, fun P hP ↦ ?_⟩
  rcases Finset.mem_union.mp (Finsupp.support_add hP) with h | h <;>
    [exact h₁.2 h; exact h₂.2 h]

/-- Any nonnegative multiple of a place `Q ∉ S` belongs to `divisorsSupportedOutside S`. -/
theorem nsmul_ofPoint_mem_divisorsSupportedOutside {S : Set (Place k F)} {Q : Place k F}
    (hQ : Q ∉ S) (n : ℕ) :
    n • AlgebraicGeometry.WeilDivisor.ofPoint Q ∈ divisorsSupportedOutside S := by
  refine ⟨nsmul_nonneg (AlgebraicGeometry.WeilDivisor.ofPoint_nonneg Q) n, fun P hP ↦ ?_⟩
  have hsub := Finsupp.support_smul (b := n) (g := AlgebraicGeometry.WeilDivisor.ofPoint Q) hP
  rw [AlgebraicGeometry.WeilDivisor.support_ofPoint, Finset.mem_singleton] at hsub
  exact hsub ▸ hQ

/-- `divisorsSupportedOutside S` is inhabited by `0`. -/
instance instInhabitedDivisorsSupportedOutside (S : Set (Place k F)) :
    Inhabited ↥(divisorsSupportedOutside S) := ⟨⟨0, zero_mem_divisorsSupportedOutside S⟩⟩

/-- `divisorsSupportedOutside S` is a join-semilattice under componentwise `⊔`. -/
noncomputable instance instSemilatticeSupDivisorsSupportedOutside (S : Set (Place k F)) :
    SemilatticeSup ↥(divisorsSupportedOutside S) where
  sup D₁ D₂ := ⟨D₁.1 ⊔ D₂.1, sup_mem_divisorsSupportedOutside D₁.2 D₂.2⟩
  le_sup_left _ _ := le_sup_left (a := (_ : Divisor k F))
  le_sup_right _ _ := le_sup_right (a := (_ : Divisor k F))
  sup_le _ _ _ h₁ h₂ := sup_le (a := (_ : Divisor k F)) h₁ h₂

/-- `divisorsSupportedOutside S` is upward directed under the divisor partial order. -/
instance instIsDirectedOrderDivisorsSupportedOutside (S : Set (Place k F)) :
    IsDirectedOrder ↥(divisorsSupportedOutside S) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁ ⊔ D₂, le_sup_left (α := ↥(divisorsSupportedOutside S)),
    le_sup_right (α := ↥(divisorsSupportedOutside S))⟩⟩

/-- Along the directed net `divisorsSupportedOutside S` for `S ≠ Set.univ`, `degree → +∞`. -/
theorem tendsto_degree_atTop_divisorsSupportedOutside (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS : S ≠ Set.univ) :
    Filter.Tendsto (fun D : ↥(divisorsSupportedOutside S) ↦ Divisor.degree D.1)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro M
  obtain ⟨Q, hQ⟩ := (Set.ne_univ_iff_exists_notMem S).mp hS
  obtain ⟨n, hn⟩ := Divisor.exists_le_degree_add_nsmul_ofPoint hF 0 Q M; rw [zero_add] at hn
  exact ⟨⟨n • AlgebraicGeometry.WeilDivisor.ofPoint Q,
      nsmul_ofPoint_mem_divisorsSupportedOutside hQ n⟩,
    fun D hD ↦ hn.trans (Divisor.degree_le_of_le hD)⟩

/-- For `S ≠ Set.univ`, `Divisor.degree D.1` is eventually at least `M` along
`divisorsSupportedOutside S`. -/
theorem eventually_degree_ge_divisorsSupportedOutside (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS : S ≠ Set.univ) (M : ℤ) :
    ∀ᶠ D : ↥(divisorsSupportedOutside S) in Filter.atTop, M ≤ Divisor.degree D.1 :=
  (tendsto_degree_atTop_divisorsSupportedOutside hF hS).eventually_ge_atTop M

/-- Every section in `riemannRochSpace D` for `D ∈ divisorsSupportedOutside S` lies in
`holomorphyRing S`. -/
theorem riemannRochSpace_le_holomorphyRing {S : Set (Place k F)} {D : Divisor k F}
    (hD : D ∈ divisorsSupportedOutside S) :
    (riemannRochSpace D : Set F) ⊆ (holomorphyRing S : Set F) := fun _ hf ↦
  mem_holomorphyRing_iff.mpr fun _ hP ↦
    mem_integers_of_mem_riemannRochSpace
      (fun hsupp ↦ (mem_divisorsSupportedOutside_iff.mp hD).2 hsupp hP) hf

/-- Canonical inclusion of `riemannRochSpace D` into `holomorphyRing S`. -/
def riemannRochToHolomorphy {S : Set (Place k F)} {D : Divisor k F}
    (hD : D ∈ divisorsSupportedOutside S) (x : riemannRochSpace D) : ↥(holomorphyRing S) :=
  ⟨(x : F), riemannRochSpace_le_holomorphyRing hD x.2⟩

/-- Unfolding lemma for `riemannRochToHolomorphy`. -/
theorem riemannRochToHolomorphy_def {S : Set (Place k F)} {D : Divisor k F}
    (hD : D ∈ divisorsSupportedOutside S) (x : riemannRochSpace D) :
    riemannRochToHolomorphy hD x = ⟨(x : F), riemannRochSpace_le_holomorphyRing hD x.2⟩ := by rfl

@[simp]
theorem coe_riemannRochToHolomorphy {S : Set (Place k F)} {D : Divisor k F}
    (hD : D ∈ divisorsSupportedOutside S) (x : riemannRochSpace D) :
    (riemannRochToHolomorphy hD x : F) = (x : F) := by rfl

/-- `riemannRochToHolomorphy hD` is injective. -/
theorem riemannRochToHolomorphy_injective {S : Set (Place k F)} {D : Divisor k F}
    (hD : D ∈ divisorsSupportedOutside S) : Function.Injective (riemannRochToHolomorphy hD) :=
  fun _ _ h ↦ Subtype.ext (by simpa only [coe_riemannRochToHolomorphy] using congrArg Subtype.val h)

/-- Coordinatewise inclusion of `d`-tuples in `riemannRochSpace D` into
`Fin d → holomorphyRing S`. -/
def riemannRochTupleToHolomorphy {S : Set (Place k F)} {D : Divisor k F}
    (hD : D ∈ divisorsSupportedOutside S) (d : ℕ)
    (a : Fin d → riemannRochSpace D) : Fin d → ↥(holomorphyRing S) :=
  fun i ↦ riemannRochToHolomorphy hD (a i)

/-- Unfolding lemma for `riemannRochTupleToHolomorphy`. -/
theorem riemannRochTupleToHolomorphy_def {S : Set (Place k F)} {D : Divisor k F}
    (hD : D ∈ divisorsSupportedOutside S) (d : ℕ) (a : Fin d → riemannRochSpace D) :
    riemannRochTupleToHolomorphy hD d a = fun i ↦ riemannRochToHolomorphy hD (a i) := by rfl

@[simp]
theorem riemannRochTupleToHolomorphy_apply {S : Set (Place k F)} {D : Divisor k F}
    (hD : D ∈ divisorsSupportedOutside S) (d : ℕ) (a : Fin d → riemannRochSpace D) (i : Fin d) :
    riemannRochTupleToHolomorphy hD d a i = riemannRochToHolomorphy hD (a i) := by rfl

/-- `riemannRochTupleToHolomorphy hD d` is injective. -/
theorem riemannRochTupleToHolomorphy_injective {S : Set (Place k F)} {D : Divisor k F}
    (hD : D ∈ divisorsSupportedOutside S) (d : ℕ) :
    Function.Injective (riemannRochTupleToHolomorphy hD d) :=
  fun _ _ h ↦ funext fun i ↦ riemannRochToHolomorphy_injective hD (congrFun h i)

@[simp]
theorem holomorphyToCompletionIntegersTuple_riemannRochTupleToHolomorphy
    {S : Set (Place k F)} {D : Divisor k F} (hD : D ∈ divisorsSupportedOutside S)
    {P : Place k F} (hP : P ∈ S) (d : ℕ) (a : Fin d → riemannRochSpace D) :
    holomorphyToCompletionIntegersTuple hP d (riemannRochTupleToHolomorphy hD d a) =
      fun i ↦ P.completionIntegersEmbedding
        ⟨(a i : F), mem_integers_of_mem_riemannRochSpace
          (fun h ↦ (mem_divisorsSupportedOutside_iff.mp hD).2 h hP) (a i).2⟩ := by
  ext i
  rw [holomorphyToCompletionIntegersTuple_apply, riemannRochTupleToHolomorphy_apply,
    coe_holomorphyToCompletionIntegers, coe_riemannRochToHolomorphy,
    Place.completionIntegersEmbedding_apply]

/-- The proportion of `d`-tuples in `riemannRochSpace D.1` landing in `A ⊆ (holomorphyRing S)^d`,
normalized by `(Nat.card k) ^ (Divisor.dim D.1 * d)`. -/
noncomputable def boxDensityRatio (S : Set (Place k F)) (d : ℕ)
    (A : Set (Fin d → ↥(holomorphyRing S))) (D : ↥(divisorsSupportedOutside S)) : ℝ :=
  (Nat.card {a : Fin d → riemannRochSpace D.1 // riemannRochTupleToHolomorphy D.2 d a ∈ A} : ℝ) /
    ((Nat.card k : ℝ) ^ (Divisor.dim D.1 * d))

/-- Unfolding lemma for `boxDensityRatio`. -/
theorem boxDensityRatio_def (S : Set (Place k F)) (d : ℕ)
    (A : Set (Fin d → ↥(holomorphyRing S))) (D : ↥(divisorsSupportedOutside S)) :
    boxDensityRatio S d A D =
      (Nat.card {a : Fin d → riemannRochSpace D.1 //
          riemannRochTupleToHolomorphy D.2 d a ∈ A} : ℝ) /
        ((Nat.card k : ℝ) ^ (Divisor.dim D.1 * d)) := by rfl

@[simp]
theorem boxDensityRatio_empty (S : Set (Place k F)) (d : ℕ)
    (D : ↥(divisorsSupportedOutside S)) : boxDensityRatio S d ∅ D = 0 := by
  simp [boxDensityRatio_def]

/-- `boxDensityRatio` is always nonnegative. -/
theorem boxDensityRatio_nonneg (S : Set (Place k F)) (d : ℕ)
    (A : Set (Fin d → ↥(holomorphyRing S))) (D : ↥(divisorsSupportedOutside S)) :
    0 ≤ boxDensityRatio S d A D := by rw [boxDensityRatio_def]; positivity

private theorem natCard_tuple_riemannRochSpace (hF : IsFunctionField k F)
    (D : Divisor k F) (d : ℕ) :
    Nat.card (Fin d → riemannRochSpace D) = Nat.card k ^ (Divisor.dim D * d) := by
  rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    natCard_riemannRochSpace hF D, ← pow_mul]

private theorem finite_tuple_riemannRochSpace [Finite k] (hF : IsFunctionField k F)
    (D : Divisor k F) (d : ℕ) : Finite (Fin d → riemannRochSpace D) := by
  have _ := finiteDimensional_riemannRochSpace hF D
  have _ : Finite (riemannRochSpace D) := Module.finite_of_finite k
  exact Pi.finite

@[simp]
theorem boxDensityRatio_univ [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (D : ↥(divisorsSupportedOutside S)) :
    boxDensityRatio S d Set.univ D = 1 := by
  rw [boxDensityRatio_def]
  have hcard : Nat.card {a : Fin d → riemannRochSpace D.1 //
      riemannRochTupleToHolomorphy D.2 d a ∈ (Set.univ : Set _)} =
      Nat.card k ^ (Divisor.dim D.1 * d) := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Set.mem_univ _),
      natCard_tuple_riemannRochSpace hF D.1 d]
  rw [hcard, Nat.cast_pow]
  exact div_self (pow_pos (by exact_mod_cast Nat.card_pos (α := k)) _).ne'

/-- `boxDensityRatio` is bounded above by `1`. -/
theorem boxDensityRatio_le_one [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S)))
    (D : ↥(divisorsSupportedOutside S)) : boxDensityRatio S d A D ≤ 1 := by
  have _ := finite_tuple_riemannRochSpace hF D.1 d; rw [boxDensityRatio_def]
  have hle : Nat.card {a : Fin d → riemannRochSpace D.1 //
      riemannRochTupleToHolomorphy D.2 d a ∈ A} ≤ Nat.card k ^ (Divisor.dim D.1 * d) :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
      (natCard_tuple_riemannRochSpace hF D.1 d)
  rw [div_le_one (pow_pos (by exact_mod_cast Nat.card_pos (α := k)) _)]; exact_mod_cast hle

/-- `boxDensityRatio` is monotone with respect to set inclusion. -/
theorem boxDensityRatio_mono [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ} {A B : Set (Fin d → ↥(holomorphyRing S))} (hAB : A ⊆ B)
    (D : ↥(divisorsSupportedOutside S)) :
    boxDensityRatio S d A D ≤ boxDensityRatio S d B D := by
  have _ := finite_tuple_riemannRochSpace hF D.1 d; rw [boxDensityRatio_def, boxDensityRatio_def]
  have hinj : Function.Injective
      (fun x : {a : Fin d → riemannRochSpace D.1 // riemannRochTupleToHolomorphy D.2 d a ∈ A} ↦
        (⟨x.1, hAB x.2⟩ :
          {a : Fin d → riemannRochSpace D.1 // riemannRochTupleToHolomorphy D.2 d a ∈ B})) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by injection h with h1; exact Subtype.ext h1
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective _ hinj)
    (by positivity)

/-- `boxDensityRatio` is additive on disjoint subsets. -/
theorem boxDensityRatio_disjoint_union [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ} {A B : Set (Fin d → ↥(holomorphyRing S))} (hAB : Disjoint A B)
    (D : ↥(divisorsSupportedOutside S)) :
    boxDensityRatio S d (A ∪ B) D = boxDensityRatio S d A D + boxDensityRatio S d B D := by
  classical
  have _ := finite_tuple_riemannRochSpace hF D.1 d
  let f := riemannRochTupleToHolomorphy D.2 d
  have hcard : Nat.card (f ⁻¹' (A ∪ B) : Set _) =
      Nat.card (f ⁻¹' A : Set _) + Nat.card (f ⁻¹' B : Set _) := by
    change Nat.card (f ⁻¹' A ∪ f ⁻¹' B : Set _) = _
    rw [Nat.card_congr (Equiv.Set.union (hAB.preimage f)), Nat.card_sum]
  rw [boxDensityRatio_def, boxDensityRatio_def, boxDensityRatio_def]
  change (Nat.card (f ⁻¹' (A ∪ B) : Set _) : ℝ) / _ =
    (Nat.card (f ⁻¹' A : Set _) : ℝ) / _ + (Nat.card (f ⁻¹' B : Set _) : ℝ) / _
  rw [hcard, Nat.cast_add, add_div]

/-- `boxDensityRatio` is finitely subadditive under unions. -/
theorem boxDensityRatio_union_le [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A B : Set (Fin d → ↥(holomorphyRing S)))
    (D : ↥(divisorsSupportedOutside S)) :
    boxDensityRatio S d (A ∪ B) D ≤ boxDensityRatio S d A D + boxDensityRatio S d B D := by
  rw [← Set.union_sdiff_self, boxDensityRatio_disjoint_union hF disjoint_sdiff_self_right D]
  exact add_le_add_right (boxDensityRatio_mono hF Set.sdiff_subset D) _

/-- `boxDensityRatio` of the complement equals `1 - boxDensityRatio`. -/
theorem boxDensityRatio_compl [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S)))
    (D : ↥(divisorsSupportedOutside S)) :
    boxDensityRatio S d Aᶜ D = 1 - boxDensityRatio S d A D := by
  have h := boxDensityRatio_disjoint_union hF disjoint_compl_right D (A := A)
  rw [Set.union_compl_self, boxDensityRatio_univ hF] at h; linarith

/-- Removing `B` from `A` changes `boxDensityRatio` by at most `boxDensityRatio S d B D`. -/
theorem abs_boxDensityRatio_diff_sub_le [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A B : Set (Fin d → ↥(holomorphyRing S)))
    (D : ↥(divisorsSupportedOutside S)) :
    |boxDensityRatio S d (A \ B) D - boxDensityRatio S d A D| ≤ boxDensityRatio S d B D := by
  have hdisj : Disjoint (A \ B) (A ∩ B) := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.2
  have hEq : boxDensityRatio S d A D =
      boxDensityRatio S d (A \ B) D + boxDensityRatio S d (A ∩ B) D := by
    conv_lhs => rw [(Set.sdiff_union_inter A B).symm]
    exact boxDensityRatio_disjoint_union hF hdisj D
  have hnn := boxDensityRatio_nonneg S d (A ∩ B) D
  have hle := boxDensityRatio_mono hF (Set.inter_subset_right (s := A) (t := B)) D
  rw [abs_le]; constructor <;> linarith

/-- The upper natural density `ρ̄_S(A)` of a subset `A ⊆ (holomorphyRing S)^d`. -/
noncomputable def upperDensity (S : Set (Place k F)) (d : ℕ)
    (A : Set (Fin d → ↥(holomorphyRing S))) : ℝ :=
  Filter.limsup (boxDensityRatio S d A) Filter.atTop

/-- Unfolding lemma for `upperDensity`. -/
theorem upperDensity_def (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    upperDensity S d A = Filter.limsup (boxDensityRatio S d A) Filter.atTop := by rfl

/-- The lower natural density `ρ̲_S(A)` of a subset `A ⊆ (holomorphyRing S)^d`. -/
noncomputable def lowerDensity (S : Set (Place k F)) (d : ℕ)
    (A : Set (Fin d → ↥(holomorphyRing S))) : ℝ :=
  Filter.liminf (boxDensityRatio S d A) Filter.atTop

/-- Unfolding lemma for `lowerDensity`. -/
theorem lowerDensity_def (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    lowerDensity S d A = Filter.liminf (boxDensityRatio S d A) Filter.atTop := by rfl

/-- Predicate asserting that `A ⊆ (holomorphyRing S)^d` has natural density `ρ`. -/
def HasNaturalDensity (S : Set (Place k F)) (d : ℕ)
    (A : Set (Fin d → ↥(holomorphyRing S))) (ρ : ℝ) : Prop :=
  Filter.Tendsto (boxDensityRatio S d A) Filter.atTop (𝓝 ρ)

/-- Unfolding lemma for `HasNaturalDensity`. -/
theorem hasNaturalDensity_def (S : Set (Place k F)) (d : ℕ)
    (A : Set (Fin d → ↥(holomorphyRing S))) (ρ : ℝ) :
    HasNaturalDensity S d A ρ ↔ Filter.Tendsto (boxDensityRatio S d A) Filter.atTop (𝓝 ρ) := by rfl

/-- The natural density `ρ_S(A)`, coinciding with `upperDensity` and `lowerDensity`. -/
noncomputable def naturalDensity (S : Set (Place k F)) (d : ℕ)
    (A : Set (Fin d → ↥(holomorphyRing S))) : ℝ := upperDensity S d A

/-- Unfolding lemma for `naturalDensity`. -/
theorem naturalDensity_def (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    naturalDensity S d A = upperDensity S d A := by rfl

private theorem isBoundedUnder_le_boxDensityRatio [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (boxDensityRatio S d A) :=
  ⟨1, Filter.eventually_map.mpr <|
    Filter.Eventually.of_forall fun D ↦ boxDensityRatio_le_one hF S d A D⟩

private theorem isBoundedUnder_ge_boxDensityRatio (S : Set (Place k F)) (d : ℕ)
    (A : Set (Fin d → ↥(holomorphyRing S))) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (boxDensityRatio S d A) :=
  ⟨0, Filter.eventually_map.mpr <|
    Filter.Eventually.of_forall fun D ↦ boxDensityRatio_nonneg S d A D⟩

private theorem isCoboundedUnder_le_boxDensityRatio (S : Set (Place k F)) (d : ℕ)
    (A : Set (Fin d → ↥(holomorphyRing S))) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (boxDensityRatio S d A) :=
  (isBoundedUnder_ge_boxDensityRatio S d A).isCobounded_le

private theorem isCoboundedUnder_ge_boxDensityRatio [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (boxDensityRatio S d A) :=
  (isBoundedUnder_le_boxDensityRatio hF S d A).isCobounded_ge

private theorem isBoundedUnder_le_add_boxDensityRatio [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A B : Set (Fin d → ↥(holomorphyRing S))) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (boxDensityRatio S d A + boxDensityRatio S d B) :=
  ⟨2, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun D ↦ by
    have hA := boxDensityRatio_le_one hF S d A D; have hB := boxDensityRatio_le_one hF S d B D
    change boxDensityRatio S d A D + boxDensityRatio S d B D ≤ 2; linarith)⟩

/-- Lower density is bounded below by any eventual lower bound on `boxDensityRatio`. -/
theorem le_lowerDensity_of_eventually_le [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ} {A : Set (Fin d → ↥(holomorphyRing S))} {c : ℝ}
    (h : ∀ᶠ D in Filter.atTop, c ≤ boxDensityRatio S d A D) : c ≤ lowerDensity S d A :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_boxDensityRatio hF S d A) h

/-- Upper density is bounded above by any eventual upper bound on `boxDensityRatio`. -/
theorem upperDensity_le_of_eventually_le {S : Set (Place k F)} {d : ℕ}
    {A : Set (Fin d → ↥(holomorphyRing S))} {c : ℝ}
    (h : ∀ᶠ D in Filter.atTop, boxDensityRatio S d A D ≤ c) : upperDensity S d A ≤ c :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_boxDensityRatio S d A) h

/-- Lower density is always nonnegative. -/
theorem lowerDensity_nonneg [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    0 ≤ lowerDensity S d A := le_lowerDensity_of_eventually_le hF
    (Filter.Eventually.of_forall fun D ↦ boxDensityRatio_nonneg S d A D)

/-- Lower density does not exceed upper density. -/
theorem lowerDensity_le_upperDensity [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    lowerDensity S d A ≤ upperDensity S d A :=
  Filter.liminf_le_limsup (isBoundedUnder_le_boxDensityRatio hF S d A)
    (isBoundedUnder_ge_boxDensityRatio S d A)

/-- Upper density is always nonnegative. -/
theorem upperDensity_nonneg [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    0 ≤ upperDensity S d A :=
  (lowerDensity_nonneg hF S d A).trans (lowerDensity_le_upperDensity hF S d A)

/-- Upper density is bounded above by `1`. -/
theorem upperDensity_le_one [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    upperDensity S d A ≤ 1 := upperDensity_le_of_eventually_le
    (Filter.Eventually.of_forall fun D ↦ boxDensityRatio_le_one hF S d A D)

/-- Lower density is bounded above by `1`. -/
theorem lowerDensity_le_one [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    lowerDensity S d A ≤ 1 :=
  (lowerDensity_le_upperDensity hF S d A).trans (upperDensity_le_one hF S d A)

/-- `upperDensity` is monotone with respect to inclusion. -/
theorem upperDensity_mono [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ} {A B : Set (Fin d → ↥(holomorphyRing S))} (hAB : A ⊆ B) :
    upperDensity S d A ≤ upperDensity S d B :=
  Filter.limsup_le_limsup (Filter.Eventually.of_forall fun D ↦ boxDensityRatio_mono hF hAB D)
    (isCoboundedUnder_le_boxDensityRatio S d A) (isBoundedUnder_le_boxDensityRatio hF S d B)

/-- `lowerDensity` is monotone with respect to inclusion. -/
theorem lowerDensity_mono [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ} {A B : Set (Fin d → ↥(holomorphyRing S))} (hAB : A ⊆ B) :
    lowerDensity S d A ≤ lowerDensity S d B :=
  Filter.liminf_le_liminf (Filter.Eventually.of_forall fun D ↦ boxDensityRatio_mono hF hAB D)
    (isBoundedUnder_ge_boxDensityRatio S d A) (isCoboundedUnder_ge_boxDensityRatio hF S d B)

/-- `upperDensity` is finitely subadditive under unions. -/
theorem upperDensity_union_le [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A B : Set (Fin d → ↥(holomorphyRing S))) :
    upperDensity S d (A ∪ B) ≤ upperDensity S d A + upperDensity S d B := by
  have hle : Filter.limsup (boxDensityRatio S d (A ∪ B)) Filter.atTop ≤
      Filter.limsup (boxDensityRatio S d A + boxDensityRatio S d B) Filter.atTop :=
    Filter.limsup_le_limsup
      (Filter.Eventually.of_forall fun D ↦ boxDensityRatio_union_le hF S d A B D)
      (isCoboundedUnder_le_boxDensityRatio S d (A ∪ B))
      (isBoundedUnder_le_add_boxDensityRatio hF S d A B)
  exact hle.trans (limsup_add_le
    (isBoundedUnder_ge_boxDensityRatio S d A) (isBoundedUnder_le_boxDensityRatio hF S d A)
    (isCoboundedUnder_le_boxDensityRatio S d B) (isBoundedUnder_le_boxDensityRatio hF S d B))

/-- Duality between `upperDensity` of the complement and `lowerDensity`. -/
theorem upperDensity_compl [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    upperDensity S d Aᶜ = 1 - lowerDensity S d A := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := Filter.eventually_lt_of_lt_liminf
      (show 1 - (1 - lowerDensity S d A + ε) < lowerDensity S d A by linarith)
      (isBoundedUnder_ge_boxDensityRatio S d A)
    refine upperDensity_le_of_eventually_le (hev.mono fun D hD ↦ ?_)
    rw [boxDensityRatio_compl hF]; linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := Filter.eventually_lt_of_limsup_lt
      (show upperDensity S d Aᶜ < upperDensity S d Aᶜ + ε by linarith)
      (isBoundedUnder_le_boxDensityRatio hF S d Aᶜ)
    have hlow : 1 - (upperDensity S d Aᶜ + ε) ≤ lowerDensity S d A :=
      le_lowerDensity_of_eventually_le hF
        (hev.mono fun D hD ↦ by rw [boxDensityRatio_compl hF] at hD; linarith)
    linarith

/-- Duality between `lowerDensity` of the complement and `upperDensity`. -/
theorem lowerDensity_compl [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    lowerDensity S d Aᶜ = 1 - upperDensity S d A := by
  have h := upperDensity_compl hF S d Aᶜ; rw [compl_compl] at h; linarith

/-- If `A` has natural density `ρ`, then `upperDensity S d A = ρ`. -/
theorem HasNaturalDensity.upperDensity_eq {S : Set (Place k F)} {d : ℕ}
    {A : Set (Fin d → ↥(holomorphyRing S))} {ρ : ℝ} (h : HasNaturalDensity S d A ρ) :
    upperDensity S d A = ρ := h.limsup_eq

/-- If `A` has natural density `ρ`, then `lowerDensity S d A = ρ`. -/
theorem HasNaturalDensity.lowerDensity_eq {S : Set (Place k F)} {d : ℕ}
    {A : Set (Fin d → ↥(holomorphyRing S))} {ρ : ℝ} (h : HasNaturalDensity S d A ρ) :
    lowerDensity S d A = ρ := h.liminf_eq

/-- If `A` has natural density `ρ`, then `naturalDensity S d A = ρ`. -/
theorem HasNaturalDensity.naturalDensity_eq {S : Set (Place k F)} {d : ℕ}
    {A : Set (Fin d → ↥(holomorphyRing S))} {ρ : ℝ} (h : HasNaturalDensity S d A ρ) :
    naturalDensity S d A = ρ := h.upperDensity_eq

/-- Any natural density is nonnegative. -/
theorem HasNaturalDensity.nonneg [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ} {A : Set (Fin d → ↥(holomorphyRing S))} {ρ : ℝ}
    (h : HasNaturalDensity S d A ρ) : 0 ≤ ρ := h.upperDensity_eq ▸ upperDensity_nonneg hF S d A

/-- Any natural density is at most `1`. -/
theorem HasNaturalDensity.le_one [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ} {A : Set (Fin d → ↥(holomorphyRing S))} {ρ : ℝ}
    (h : HasNaturalDensity S d A ρ) : ρ ≤ 1 := h.upperDensity_eq ▸ upperDensity_le_one hF S d A

/-- The empty set has natural density `0`. -/
@[simp]
theorem hasNaturalDensity_empty (S : Set (Place k F)) (d : ℕ) : HasNaturalDensity S d ∅ 0 := by
  rw [hasNaturalDensity_def]
  exact (tendsto_const_nhds : Filter.Tendsto (fun _ : ↥(divisorsSupportedOutside S) ↦ (0 : ℝ))
    Filter.atTop (𝓝 0)).congr fun D ↦ (boxDensityRatio_empty S d D).symm

/-- The full space `(holomorphyRing S)^d` has natural density `1`. -/
theorem hasNaturalDensity_univ [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) : HasNaturalDensity S d Set.univ 1 := by
  rw [hasNaturalDensity_def]
  exact (tendsto_const_nhds : Filter.Tendsto (fun _ : ↥(divisorsSupportedOutside S) ↦ (1 : ℝ))
    Filter.atTop (𝓝 1)).congr fun D ↦ (boxDensityRatio_univ hF S d D).symm

@[simp]
theorem upperDensity_empty (S : Set (Place k F)) (d : ℕ) : upperDensity S d ∅ = 0 :=
  (hasNaturalDensity_empty S d).upperDensity_eq

@[simp]
theorem upperDensity_univ [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) : upperDensity S d Set.univ = 1 :=
  (hasNaturalDensity_univ hF S d).upperDensity_eq

/-- Characterization of existence of natural density via equality of upper and lower densities. -/
theorem hasNaturalDensity_iff_upperDensity_eq_lowerDensity [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    (∃ ρ, HasNaturalDensity S d A ρ) ↔ upperDensity S d A = lowerDensity S d A :=
  ⟨fun ⟨_, hρ⟩ ↦ hρ.upperDensity_eq.trans hρ.lowerDensity_eq.symm, fun hEq ↦
    ⟨upperDensity S d A, tendsto_of_le_liminf_of_limsup_le (le_of_eq hEq) le_rfl
      (isBoundedUnder_le_boxDensityRatio hF S d A) (isBoundedUnder_ge_boxDensityRatio S d A)⟩⟩

/-- `A` has natural density `0` whenever `upperDensity S d A = 0`. -/
theorem hasNaturalDensity_of_upperDensity_eq_zero [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ} {A : Set (Fin d → ↥(holomorphyRing S))}
    (h : upperDensity S d A = 0) : HasNaturalDensity S d A 0 := by
  have hlow := le_antisymm ((lowerDensity_le_upperDensity hF S d A).trans_eq h)
    (lowerDensity_nonneg hF S d A)
  exact tendsto_of_le_liminf_of_limsup_le (le_of_eq hlow.symm) (le_of_eq h)
    (isBoundedUnder_le_boxDensityRatio hF S d A) (isBoundedUnder_ge_boxDensityRatio S d A)

/-- `A` has natural density `0` if and only if `upperDensity S d A = 0`. -/
theorem hasNaturalDensity_zero_iff_upperDensity_eq_zero [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (A : Set (Fin d → ↥(holomorphyRing S))) :
    HasNaturalDensity S d A 0 ↔ upperDensity S d A = 0 :=
  ⟨HasNaturalDensity.upperDensity_eq, hasNaturalDensity_of_upperDensity_eq_zero hF⟩

/-- Natural density is additive on disjoint subsets. -/
theorem HasNaturalDensity.add_disjoint [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ} {A B : Set (Fin d → ↥(holomorphyRing S))}
    (hAB : Disjoint A B) {ρA ρB : ℝ}
    (hA : HasNaturalDensity S d A ρA) (hB : HasNaturalDensity S d B ρB) :
    HasNaturalDensity S d (A ∪ B) (ρA + ρB) :=
  (hA.add hB).congr fun D ↦ (boxDensityRatio_disjoint_union hF hAB D).symm

/-- Natural density is additive over finite pairwise-disjoint unions. -/
theorem HasNaturalDensity.biUnion_finset [Finite k] (hF : IsFunctionField k F)
    {ι : Type*} {S : Set (Place k F)} {d : ℕ} (I : Finset ι)
    {A : ι → Set (Fin d → ↥(holomorphyRing S))} {ρ : ι → ℝ}
    (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hA : ∀ i ∈ I, HasNaturalDensity S d (A i) (ρ i)) :
    HasNaturalDensity S d (⋃ i ∈ I, A i) (∑ i ∈ I, ρ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i₀ J hi₀ ih =>
    have hdisj_head : Disjoint (A i₀) (⋃ j ∈ J, A j) := Set.disjoint_iUnion₂_right.mpr
      fun j hj ↦ hdisj (Finset.mem_insert_self i₀ J) (Finset.mem_insert_of_mem hj)
        (fun hEq ↦ hi₀ (hEq ▸ hj))
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi₀]
    exact (hA i₀ (Finset.mem_insert_self i₀ J)).add_disjoint hF hdisj_head
      (ih (hdisj.subset (Finset.subset_insert i₀ J)) fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

/-- If `A` has natural density `ρ`, then `Aᶜ` has natural density `1 - ρ`. -/
theorem HasNaturalDensity.compl [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ} {A : Set (Fin d → ↥(holomorphyRing S))} {ρ : ℝ}
    (hA : HasNaturalDensity S d A ρ) : HasNaturalDensity S d Aᶜ (1 - ρ) :=
  (tendsto_const_nhds.sub hA).congr fun D ↦ (boxDensityRatio_compl hF S d A D).symm

/-- Removing a set of upper density `0` preserves natural density. -/
theorem HasNaturalDensity.diff_of_upperDensity_zero [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ} {A B : Set (Fin d → ↥(holomorphyRing S))} {ρ : ℝ}
    (hA : HasNaturalDensity S d A ρ) (hB : upperDensity S d B = 0) :
    HasNaturalDensity S d (A \ B) ρ := by
  have hdiff : Filter.Tendsto
      (fun D ↦ boxDensityRatio S d (A \ B) D - boxDensityRatio S d A D) Filter.atTop (𝓝 0) :=
    squeeze_zero_norm (fun D ↦ by
      rw [Real.norm_eq_abs]; exact abs_boxDensityRatio_diff_sub_le hF S d A B D)
      (hasNaturalDensity_of_upperDensity_eq_zero hF hB)
  have hsum := hdiff.add hA
  rw [zero_add] at hsum; exact hsum.congr fun D ↦ sub_add_cancel _ _

end NaturalDensity

/-! ### Part 2: Finite-place local-to-global cylinder density -/

section FiniteLocalToGlobal

/-- The set of `d`-tuples in `holomorphyRing S` whose local image at `P ∈ S` lies in `U_P`. -/
def localMemAt {S : Set (Place k F)} {P : Place k F} (hP : P ∈ S) (d : ℕ)
    (U_P : Set (Fin d → P.completionPlace.integers)) : Set (Fin d → ↥(holomorphyRing S)) :=
  {a | holomorphyToCompletionIntegersTuple hP d a ∈ U_P}

/-- Unfolding lemma for `localMemAt`. -/
theorem localMemAt_def {S : Set (Place k F)} {P : Place k F} (hP : P ∈ S) (d : ℕ)
    (U_P : Set (Fin d → P.completionPlace.integers)) :
    localMemAt hP d U_P = {a | holomorphyToCompletionIntegersTuple hP d a ∈ U_P} := by rfl

@[simp]
theorem mem_localMemAt_iff {S : Set (Place k F)} {P : Place k F} (hP : P ∈ S) {d : ℕ}
    {U_P : Set (Fin d → P.completionPlace.integers)} {a : Fin d → ↥(holomorphyRing S)} :
    a ∈ localMemAt hP d U_P ↔ holomorphyToCompletionIntegersTuple hP d a ∈ U_P := by rfl

/-- The set of `d`-tuples in `holomorphyRing S` satisfying `a ∈ U P` at every `P ∈ S ∩ T`. -/
def localFamilySet (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers))
    (T : Set (Place k F)) : Set (Fin d → ↥(holomorphyRing S)) :=
  {a | ∀ (P : Place k F) (hP : P ∈ S), P ∈ T → holomorphyToCompletionIntegersTuple hP d a ∈ U P}

/-- Unfolding lemma for `localFamilySet`. -/
theorem localFamilySet_def (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)) (T : Set (Place k F)) :
    localFamilySet S d U T =
      {a | ∀ (P : Place k F) (hP : P ∈ S), P ∈ T →
        holomorphyToCompletionIntegersTuple hP d a ∈ U P} := by rfl

/-- Membership characterization for `localFamilySet`. -/
theorem mem_localFamilySet_iff {S : Set (Place k F)} {d : ℕ}
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    {T : Set (Place k F)} {a : Fin d → ↥(holomorphyRing S)} : a ∈ localFamilySet S d U T ↔
      ∀ (P : Place k F) (hP : P ∈ S), P ∈ T →
        holomorphyToCompletionIntegersTuple hP d a ∈ U P := by rfl

/-- The high-degree local tail set `{a ∈ (holomorphyRing S)^d | ∃ P ∈ S_t, a ∈ U P}`. -/
def localTailSet (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)) (t : ℕ) :
    Set (Fin d → ↥(holomorphyRing S)) := {a | ∃ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t),
    holomorphyToCompletionIntegersTuple (placesOfDegreeGe_subset S t hP) d a ∈ U P}

/-- Unfolding lemma for `localTailSet`. -/
theorem localTailSet_def (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)) (t : ℕ) :
    localTailSet S d U t =
      {a | ∃ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t),
        holomorphyToCompletionIntegersTuple (placesOfDegreeGe_subset S t hP) d a ∈ U P} := by rfl

/-- Membership characterization for `localTailSet`. -/
theorem mem_localTailSet_iff {S : Set (Place k F)} {d : ℕ}
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)} {t : ℕ}
    {a : Fin d → ↥(holomorphyRing S)} : a ∈ localTailSet S d U t ↔
      ∃ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t),
        holomorphyToCompletionIntegersTuple (placesOfDegreeGe_subset S t hP) d a ∈ U P := by rfl

/-- `localTailSet S d U` decreases as `t` increases. -/
theorem localTailSet_antitone (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)) :
    Antitone (localTailSet S d U) :=
  fun _ _ hle _ ⟨P, hP, ha⟩ ↦ ⟨P, placesOfDegreeGe_antitone S hle hP, ha⟩

/-- The local hit-set map `π : (holomorphyRing S)^d → Set (Place k F)` sending `a` to the set of
places `P ∈ S` at which the local image of `a` lies in `U P`. -/
def localHitMap (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers))
    (a : Fin d → ↥(holomorphyRing S)) : Set (Place k F) :=
  {P | ∃ hP : P ∈ S, holomorphyToCompletionIntegersTuple hP d a ∈ U P}

/-- Unfolding lemma for `localHitMap`. -/
theorem localHitMap_def (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers))
    (a : Fin d → ↥(holomorphyRing S)) : localHitMap S d U a =
      {P | ∃ hP : P ∈ S, holomorphyToCompletionIntegersTuple hP d a ∈ U P} := by rfl

/-- Membership characterization for `localHitMap`. -/
theorem mem_localHitMap_iff {S : Set (Place k F)} {d : ℕ}
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    {a : Fin d → ↥(holomorphyRing S)} {P : Place k F} : P ∈ localHitMap S d U a ↔
      ∃ hP : P ∈ S, holomorphyToCompletionIntegersTuple hP d a ∈ U P := by rfl

/-- Every place in `localHitMap S d U a` belongs to `S`. -/
theorem localHitMap_subset (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers))
    (a : Fin d → ↥(holomorphyRing S)) : localHitMap S d U a ⊆ S := fun _ ⟨hP, _⟩ ↦ hP

private theorem prod_sub_prod_le_sum {α : Type*} (T : Finset α) {x y : α → ℝ}
    (hx0 : ∀ i ∈ T, 0 ≤ x i) (hxy : ∀ i ∈ T, x i ≤ y i) (hy1 : ∀ i ∈ T, y i ≤ 1) :
    (∏ i ∈ T, y i) - (∏ i ∈ T, x i) ≤ ∑ i ∈ T, (y i - x i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hx_s : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx0 i (Finset.mem_insert_of_mem hi)
    have hxy_s : ∀ i ∈ s, x i ≤ y i := fun i hi ↦ hxy i (Finset.mem_insert_of_mem hi)
    have hy_s : ∀ i ∈ s, y i ≤ 1 := fun i hi ↦ hy1 i (Finset.mem_insert_of_mem hi)
    have hprod_y_le := Finset.prod_le_one₀ (fun i hi ↦ le_trans (hx_s i hi) (hxy_s i hi)) hy_s
    have hprod_le := Finset.prod_le_prod₀ hx_s hxy_s
    have hxa_le := (hxy a (Finset.mem_insert_self a s)).trans (hy1 a (Finset.mem_insert_self a s))
    have hterm1 := mul_le_of_le_one_right (sub_nonneg.mpr (hxy a (Finset.mem_insert_self a s)))
      hprod_y_le
    have hterm2 := mul_le_of_le_one_left (sub_nonneg.mpr hprod_le) hxa_le
    have hih := ih hx_s hxy_s hy_s; linarith

/-- Finite-place local-to-global cylinder density: for any proper subset `S ≠ Set.univ` of places,
finite subset `T ⊆ S`, and boundary-null sets `U P ⊆ (P.completionPlace.integers)^d`, the set of
tuples in `(holomorphyRing S)^d` lying locally in `U P` for all `P ∈ T` has natural density equal
to `∏ P ∈ T, (placeProductHaarMeasure hF P d (U P)).toReal`. -/
theorem hasNaturalDensity_finite_inter [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ)
    (T : Finset (Place k F)) (hTS : (T : Set (Place k F)) ⊆ S) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_bd : ∀ P ∈ T, placeProductHaarMeasure hF P d (frontier (U P)) = 0) :
    HasNaturalDensity S d
      {a | ∀ (P : Place k F) (hP : P ∈ T), holomorphyToCompletionIntegersTuple (hTS hP) d a ∈ U P}
      (∏ P ∈ T, (placeProductHaarMeasure hF P d (U P)).toReal) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simpa using hasNaturalDensity_univ hF S d
  rw [hasNaturalDensity_def, Metric.tendsto_nhds]; intro ε hε
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hTne.card_pos
  have hsand : ∀ P : Place k F, ∃ (e : ℕ) (C B : Set (Fin d → P.completionPlace.integers)),
      P ∈ T → IsCylinderAtLevel P d e C ∧ IsCylinderAtLevel P d e B ∧
        C ⊆ U P ∧ U P ⊆ B ∧ (placeProductHaarMeasure hF P d B).toReal -
          (placeProductHaarMeasure hF P d C).toReal < ε / T.card := fun P ↦ by
    by_cases hP : P ∈ T
    · obtain ⟨e, C, B, hC, hB, hCU, hUB, hdiff⟩ :=
        exists_isCylinderAtLevel_sandwich hF P d (hU_bd P hP) (div_pos hε hTpos)
      exact ⟨e, C, B, fun _ ↦ ⟨hC, hB, hCU, hUB, hdiff⟩⟩
    · exact ⟨0, ∅, ∅, fun h ↦ absurd h hP⟩
  choose e C B hCB using hsand; obtain ⟨K, hK⟩ := exists_deg_bound_dim_sub hF
  let A_C : Set (Fin d → ↥(holomorphyRing S)) :=
    {a | ∀ (P : Place k F) (hP : P ∈ T), holomorphyToCompletionIntegersTuple (hTS hP) d a ∈ C P}
  let A_U : Set (Fin d → ↥(holomorphyRing S)) :=
    {a | ∀ (P : Place k F) (hP : P ∈ T), holomorphyToCompletionIntegersTuple (hTS hP) d a ∈ U P}
  let A_B : Set (Fin d → ↥(holomorphyRing S)) :=
    {a | ∀ (P : Place k F) (hP : P ∈ T), holomorphyToCompletionIntegersTuple (hTS hP) d a ∈ B P}
  have hAC_sub : A_C ⊆ A_U := fun _ ha P hP ↦ (hCB P hP).2.2.1 (ha P hP)
  have hAU_sub : A_U ⊆ A_B := fun _ ha P hP ↦ (hCB P hP).2.2.2.1 (ha P hP)
  filter_upwards [eventually_degree_ge_divisorsSupportedOutside hF hS_ne_univ
      (K + ∑ P ∈ T, (e P : ℤ) * P.degree)] with D hDdeg
  have hdeg : K ≤ Divisor.degree D.1 - ∑ P ∈ T, (e P : ℤ) * P.degree := by linarith
  have hratio_C : boxDensityRatio S d A_C D =
      ∏ P ∈ T, (placeProductHaarMeasure hF P d (C P)).toReal := by
    have hcyl := card_riemannRochTuple_preimage_cylinders hF hK D.2.2 T hTS e hdeg d
      (fun P _ ↦ C P) (fun P hP ↦ (hCB P hP).1)
    rw [Finset.prod_attach T (fun P ↦ (placeProductHaarMeasure hF P d (C P)).toReal)] at hcyl
    simpa only [boxDensityRatio_def, A_C, Set.mem_ofPred_eq,
      holomorphyToCompletionIntegersTuple_riemannRochTupleToHolomorphy] using hcyl
  have hratio_B : boxDensityRatio S d A_B D =
      ∏ P ∈ T, (placeProductHaarMeasure hF P d (B P)).toReal := by
    have hcyl := card_riemannRochTuple_preimage_cylinders hF hK D.2.2 T hTS e hdeg d
      (fun P _ ↦ B P) (fun P hP ↦ (hCB P hP).2.1)
    rw [Finset.prod_attach T (fun P ↦ (placeProductHaarMeasure hF P d (B P)).toReal)] at hcyl
    simpa only [boxDensityRatio_def, A_B, Set.mem_ofPred_eq,
      holomorphyToCompletionIntegersTuple_riemannRochTupleToHolomorphy] using hcyl
  have hlow_D := hratio_C ▸ boxDensityRatio_mono hF hAC_sub D
  have hhigh_D := hratio_B ▸ boxDensityRatio_mono hF hAU_sub D
  have hCU_le : ∀ P ∈ T, (placeProductHaarMeasure hF P d (C P)).toReal ≤
      (placeProductHaarMeasure hF P d (U P)).toReal := fun P hP ↦ by
    have _ := isProbabilityMeasure_placeProductHaarMeasure hF P d
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hCB P hP).2.2.1)
  have hUB_le : ∀ P ∈ T, (placeProductHaarMeasure hF P d (U P)).toReal ≤
      (placeProductHaarMeasure hF P d (B P)).toReal := fun P hP ↦ by
    have _ := isProbabilityMeasure_placeProductHaarMeasure hF P d
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hCB P hP).2.2.2.1)
  have hB_le_one : ∀ P ∈ T, (placeProductHaarMeasure hF P d (B P)).toReal ≤ 1 := fun P _ ↦ by
    have _ := isProbabilityMeasure_placeProductHaarMeasure hF P d; exact measureReal_le_one
  have hlow_U := Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) hCU_le
  have hhigh_U := Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) hUB_le
  have hgap : (∏ P ∈ T, (placeProductHaarMeasure hF P d (B P)).toReal) -
      (∏ P ∈ T, (placeProductHaarMeasure hF P d (C P)).toReal) < ε :=
    calc (∏ P ∈ T, (placeProductHaarMeasure hF P d (B P)).toReal) -
          (∏ P ∈ T, (placeProductHaarMeasure hF P d (C P)).toReal)
        ≤ ∑ P ∈ T, ((placeProductHaarMeasure hF P d (B P)).toReal -
            (placeProductHaarMeasure hF P d (C P)).toReal) :=
          prod_sub_prod_le_sum T (fun _ _ ↦ ENNReal.toReal_nonneg)
            (fun P hP ↦ (hCU_le P hP).trans (hUB_le P hP)) hB_le_one
      _ < ∑ _P ∈ T, (ε / T.card) :=
          Finset.sum_lt_sum_of_nonempty hTne fun P hP ↦ (hCB P hP).2.2.2.2
      _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne']
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- `localFamilySet` formulation of `hasNaturalDensity_finite_inter`. -/
theorem hasNaturalDensity_localFamilySet_finset [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ)
    (T : Finset (Place k F)) (hTS : (T : Set (Place k F)) ⊆ S) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_bd : ∀ P ∈ T, placeProductHaarMeasure hF P d (frontier (U P)) = 0) :
    HasNaturalDensity S d (localFamilySet S d U (T : Set (Place k F)))
      (∏ P ∈ T, (placeProductHaarMeasure hF P d (U P)).toReal) := by
  have hEq : localFamilySet S d U (T : Set (Place k F)) = {a | ∀ (P : Place k F) (hP : P ∈ T),
        holomorphyToCompletionIntegersTuple (hTS hP) d a ∈ U P} := by
    ext a; simp only [mem_localFamilySet_iff, Finset.mem_coe, Set.mem_ofPred_eq]
    exact ⟨fun ha P hP ↦ ha P (hTS hP) hP, fun ha P _ hPT ↦ ha P hPT⟩
  rw [hEq]; exact hasNaturalDensity_finite_inter hF hS_ne_univ T hTS d hU_bd

/-- Finite-signature local-to-global density: for disjoint finite sets `T_in, T_out ⊆ S`, the set
of tuples lying locally in `U P` for `P ∈ T_in` and outside `U P` for `P ∈ T_out` has natural
density `(∏ P ∈ T_in, s P) * (∏ P ∈ T_out, (1 - s P))`. -/
theorem hasNaturalDensity_finite_signature [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ)
    (T_in T_out : Finset (Place k F)) (hdisj : Disjoint T_in T_out)
    (hT_in : (T_in : Set (Place k F)) ⊆ S) (hT_out : (T_out : Set (Place k F)) ⊆ S) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ T_out, MeasurableSet (U P))
    (hU_bd_in : ∀ P ∈ T_in, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (hU_bd_out : ∀ P ∈ T_out, placeProductHaarMeasure hF P d (frontier (U P)) = 0) :
    HasNaturalDensity S d
      {a | (∀ (P : Place k F) (hP : P ∈ T_in),
          holomorphyToCompletionIntegersTuple (hT_in hP) d a ∈ U P) ∧
        (∀ (P : Place k F) (hP : P ∈ T_out),
          holomorphyToCompletionIntegersTuple (hT_out hP) d a ∉ U P)}
      ((∏ P ∈ T_in, (placeProductHaarMeasure hF P d (U P)).toReal) *
        (∏ P ∈ T_out, (1 - (placeProductHaarMeasure hF P d (U P)).toReal))) := by
  classical
  let T := T_in ∪ T_out
  have hTS : (T : Set (Place k F)) ⊆ S := by
    rw [Finset.coe_union]; exact Set.union_subset hT_in hT_out
  let V : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers) :=
    fun P ↦ if P ∈ T_in then U P else (U P)ᶜ
  have hV_bd : ∀ P ∈ T, placeProductHaarMeasure hF P d (frontier (V P)) = 0 := fun P hP ↦ by
    dsimp only [V]; split_ifs with hPin
    · exact hU_bd_in P hPin
    · rw [frontier_compl]; exact hU_bd_out P ((Finset.mem_union.mp hP).resolve_left hPin)
  have hset : {a | (∀ (P : Place k F) (hP : P ∈ T_in),
        holomorphyToCompletionIntegersTuple (hT_in hP) d a ∈ U P) ∧
      (∀ (P : Place k F) (hP : P ∈ T_out),
        holomorphyToCompletionIntegersTuple (hT_out hP) d a ∉ U P)} =
      {a | ∀ (P : Place k F) (hP : P ∈ T),
        holomorphyToCompletionIntegersTuple (hTS hP) d a ∈ V P} := by
    ext a; simp only [Set.mem_ofPred_eq, V]
    refine ⟨fun ⟨hin, hout⟩ P hP ↦ ?_, fun h ↦ ⟨fun P hPin ↦ ?_, fun P hPout ↦ ?_⟩⟩
    · split_ifs with hPin
      · exact hin P hPin
      · exact hout P ((Finset.mem_union.mp hP).resolve_left hPin)
    · simpa only [hPin, ↓reduceIte] using h P (Finset.mem_union_left T_out hPin)
    · have hnot : P ∉ T_in := Finset.disjoint_right.mp hdisj hPout
      simpa only [hnot, ↓reduceIte, Set.mem_compl_iff] using h P (Finset.mem_union_right T_in hPout)
  have hprod : ∏ P ∈ T, (placeProductHaarMeasure hF P d (V P)).toReal =
      (∏ P ∈ T_in, (placeProductHaarMeasure hF P d (U P)).toReal) *
        (∏ P ∈ T_out, (1 - (placeProductHaarMeasure hF P d (U P)).toReal)) := by
    rw [Finset.prod_union hdisj]; congr 1
    · exact Finset.prod_congr rfl fun P hPin ↦ by simp [V, hPin]
    · refine Finset.prod_congr rfl fun P hPout ↦ ?_
      have hnot : P ∉ T_in := Finset.disjoint_right.mp hdisj hPout
      have _ := isProbabilityMeasure_placeProductHaarMeasure hF P d; simp only [V, hnot, ↓reduceIte]
      rw [prob_compl_eq_one_sub (hU_meas P hPout),
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hset, ← hprod]; exact hasNaturalDensity_finite_inter hF hS_ne_univ T hTS d hV_bd

/-- Finite-union local-to-global density: for any finite `T ⊆ S`, the set of tuples lying locally
in `U P` for at least one `P ∈ T` has natural density `1 - ∏ P ∈ T, (1 - s P)`. -/
theorem hasNaturalDensity_finite_union [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ)
    (T : Finset (Place k F)) (hTS : (T : Set (Place k F)) ⊆ S) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ T, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ T, placeProductHaarMeasure hF P d (frontier (U P)) = 0) :
    HasNaturalDensity S d
      {a | ∃ (P : Place k F) (hP : P ∈ T), holomorphyToCompletionIntegersTuple (hTS hP) d a ∈ U P}
      (1 - ∏ P ∈ T, (1 - (placeProductHaarMeasure hF P d (U P)).toReal)) := by
  have hnone := hasNaturalDensity_finite_signature hF hS_ne_univ ∅ T
    (Finset.disjoint_empty_left T) (by simp) hTS d hU_meas
    (fun _ h ↦ absurd h (Finset.notMem_empty _)) hU_bd
  rw [Finset.prod_empty, one_mul] at hnone
  have hset : {a : Fin d → ↥(holomorphyRing S) | (∀ (P : Place k F) (hP : P ∈ (∅ : Finset _)),
        holomorphyToCompletionIntegersTuple (by simp at hP) d a ∈ U P) ∧
      (∀ (P : Place k F) (hP : P ∈ T),
        holomorphyToCompletionIntegersTuple (hTS hP) d a ∉ U P)}ᶜ =
      {a | ∃ (P : Place k F) (hP : P ∈ T),
        holomorphyToCompletionIntegersTuple (hTS hP) d a ∈ U P} := by ext a; simp
  simpa only [hset] using hnone.compl hF

end FiniteLocalToGlobal

/-! ### Part 3: Micheli's Local-to-Global Principle and atomic probability measure -/

section MicheliLocalToGlobal

private theorem micheli_tail_summable [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ S, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ S, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (t₀ : ℕ) (ht₀ : upperDensity S d (localTailSet S d U t₀) < 1 / 2) :
    Summable fun P : placesOfDegreeGe S t₀ ↦ (placeProductHaarMeasure hF P.1 d (U P.1)).toReal := by
  classical
  let s : Place k F → ℝ := fun P ↦ (placeProductHaarMeasure hF P d (U P)).toReal
  refine summable_of_sum_le (c := Real.log 2) (fun _ ↦ ENNReal.toReal_nonneg) fun F_sub ↦ ?_
  let T : Finset (Place k F) := F_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hTS_t₀ : (T : Set (Place k F)) ⊆ placesOfDegreeGe S t₀ := fun P hP ↦ by
    obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp hP; exact Q.2
  have hTS : (T : Set (Place k F)) ⊆ S := hTS_t₀.trans (placesOfDegreeGe_subset S t₀)
  have hden := hasNaturalDensity_finite_union hF hS_ne_univ T hTS d
    (fun P hP ↦ hU_meas P (hTS hP)) (fun P hP ↦ hU_bd P (hTS hP))
  have hsub : {a | ∃ (P : Place k F) (hP : P ∈ T),
      holomorphyToCompletionIntegersTuple (hTS hP) d a ∈ U P} ⊆ localTailSet S d U t₀ :=
    fun _ ⟨P, hP, ha⟩ ↦ ⟨P, hTS_t₀ hP, ha⟩
  have hle := hden.upperDensity_eq ▸ upperDensity_mono hF hsub
  have hprod_ge : (1 : ℝ) / 2 ≤ ∏ P ∈ T, (1 - s P) := by linarith
  have hexp_ge : ∏ P ∈ T, (1 - s P) ≤ Real.exp (-∑ P ∈ T, s P) := by
    have h1 : ∀ P ∈ T, 0 ≤ 1 - s P := fun P _ ↦ by
      have _ := isProbabilityMeasure_placeProductHaarMeasure hF P d
      have hs1 : s P ≤ 1 := measureReal_le_one; linarith
    have h2 : ∀ P ∈ T, 1 - s P ≤ Real.exp (-s P) := fun P _ ↦ by
      have hexp := Real.add_one_le_exp (-s P); linarith
    calc ∏ P ∈ T, (1 - s P) ≤ ∏ P ∈ T, Real.exp (-s P) := Finset.prod_le_prod₀ h1 h2
      _ = Real.exp (∑ P ∈ T, (-s P)) := (Real.exp_sum T fun P ↦ -s P).symm
      _ = Real.exp (-∑ P ∈ T, s P) := by rw [Finset.sum_neg_distrib]
  have hhalf_exp : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hsum_T : ∑ P ∈ T, s P ≤ Real.log 2 := by
    have := Real.exp_le_exp.mp (hhalf_exp.symm ▸ hprod_ge.trans hexp_ge); linarith
  simpa [T] using hsum_T

/-- Micheli's local-to-global principle, part (i): if the upper density of `localTailSet S d U t`
tends to `0` as `t → ∞`, then the series of local Haar measures `∑_{P ∈ S} μ_P^d(U_P)` is
summable. -/
theorem micheli_summable_measure [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ S, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ S, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (hTail : Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (localTailSet S d U t))
      Filter.atTop (𝓝 0)) :
    Summable fun P : S ↦ (placeProductHaarMeasure hF P.1 d (U P.1)).toReal := by
  classical
  let s : Place k F → ℝ := fun P ↦ (placeProductHaarMeasure hF P d (U P)).toReal
  obtain ⟨t₀, ht₀⟩ := (hTail.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have htail_sum := micheli_tail_summable hF hS_ne_univ d hU_meas hU_bd t₀ ht₀
  have htail_ind : Summable (Set.indicator (placesOfDegreeGe S t₀) s) :=
    summable_subtype_iff_indicator.mp htail_sum
  have hhead_fin := finite_diff_placesOfDegreeGe hF S t₀
  have hhead_sum : Summable (Set.indicator (S \ placesOfDegreeGe S t₀) s) :=
    summable_of_ne_finset_zero (s := hhead_fin.toFinset) fun P hP ↦
      Set.indicator_of_notMem (fun hmem ↦ hP (hhead_fin.mem_toFinset.mpr hmem)) _
  have hind_eq : Set.indicator S s = fun P ↦ Set.indicator (S \ placesOfDegreeGe S t₀) s P +
        Set.indicator (placesOfDegreeGe S t₀) s P := by
    ext P; by_cases hPS : P ∈ S
    · by_cases hPt : P ∈ placesOfDegreeGe S t₀ <;> simp [hPS, hPt]
    · have hnot1 : P ∉ S \ placesOfDegreeGe S t₀ := fun h ↦ hPS h.1
      have hnot2 : P ∉ placesOfDegreeGe S t₀ := fun h ↦ hPS h.1
      simp [hPS, hnot1, hnot2]
  exact summable_subtype_iff_indicator.mpr (hind_eq ▸ (hhead_sum.add htail_ind))

/-- Under the hypotheses of Micheli's local-to-global principle, the factor
`1 - (placeProductHaarMeasure hF P d (U P)).toReal` is unconditionally multipliable over
`{P ∈ S | P ∉ T}` for every finite `T`. -/
theorem micheli_multipliable_one_sub [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ S, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ S, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (hTail : Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (localTailSet S d U t))
      Filter.atTop (𝓝 0)) (T : Finset (Place k F)) :
    Multipliable fun P : {P : Place k F // P ∈ S ∧ P ∉ T} ↦
      (1 - (placeProductHaarMeasure hF P.1 d (U P.1)).toReal) := by
  have hsum := micheli_summable_measure hF hS_ne_univ d hU_meas hU_bd hTail
  let inj : {P : Place k F // P ∈ S ∧ P ∉ T} → S := fun P ↦ ⟨P.1, P.2.1⟩
  have hinj : Function.Injective inj := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    injection h with h1; exact Subtype.ext h1
  have hnorm : Summable fun P : {P : Place k F // P ∈ S ∧ P ∉ T} ↦
      ‖(placeProductHaarMeasure hF P.1 d (U P.1)).toReal‖ :=
    (hsum.comp_injective hinj).congr fun P ↦ by
      simp [Real.norm_of_nonneg ENNReal.toReal_nonneg, inj]
  exact multipliable_one_sub_of_summable hnorm

/-- The atomic weight `(∏_{P ∈ T} μ_P^d(U_P)) * ∏'_{P ∈ S \ T} (1 - μ_P^d(U_P))` assigned by
Micheli's local-to-global principle to a finite subset `T` of places. -/
noncomputable def micheliAtomWeight [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)) (T : Finset (Place k F)) : ℝ :=
  (∏ P ∈ T, (placeProductHaarMeasure hF P d (U P)).toReal) *
    ∏' P : {P : Place k F // P ∈ S ∧ P ∉ T}, (1 - (placeProductHaarMeasure hF P.1 d (U P.1)).toReal)

/-- Unfolding lemma for `micheliAtomWeight`. -/
theorem micheliAtomWeight_def [Finite k] (hF : IsFunctionField k F) (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)) (T : Finset (Place k F)) :
    micheliAtomWeight hF S d U T =
      (∏ P ∈ T, (placeProductHaarMeasure hF P d (U P)).toReal) *
        ∏' P : {P : Place k F // P ∈ S ∧ P ∉ T},
          (1 - (placeProductHaarMeasure hF P.1 d (U P.1)).toReal) := by rfl

/-- `micheliAtomWeight` is always nonnegative. -/
theorem micheliAtomWeight_nonneg [Finite k] (hF : IsFunctionField k F) (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers))
    (T : Finset (Place k F)) : 0 ≤ micheliAtomWeight hF S d U T := by
  rw [micheliAtomWeight_def]
  refine mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (tprod_nonneg fun P ↦ ?_)
  have _ := isProbabilityMeasure_placeProductHaarMeasure hF P.1 d
  have hs1 : (placeProductHaarMeasure hF P.1 d (U P.1)).toReal ≤ 1 := measureReal_le_one; linarith

/-- Micheli's local-to-global principle, part (iii) for finite sets: for every finite subset
`T ⊆ S`, the event `{a | localHitMap S d U a = T}` has natural density
`micheliAtomWeight hF S d U T`. -/
theorem micheli_hasNaturalDensity_singleton_finset [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ S, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ S, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (hTail : Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (localTailSet S d U t))
      Filter.atTop (𝓝 0)) (T : Finset (Place k F)) (hTS : (T : Set (Place k F)) ⊆ S) :
    HasNaturalDensity S d {a | localHitMap S d U a = (T : Set (Place k F))}
      (micheliAtomWeight hF S d U T) := by
  classical
  let s : Place k F → ℝ := fun P ↦ (placeProductHaarMeasure hF P d (U P)).toReal
  let H : ℕ → Finset (Place k F) := fun t ↦ (finite_diff_placesOfDegreeGe hF S t).toFinset
  have hmem_H : ∀ (t : ℕ) (P : Place k F), P ∈ H t ↔ P ∈ S ∧ P.degree < t := fun t P ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_sdiff, mem_placesOfDegreeGe_iff, not_and, not_le]
    exact ⟨fun ⟨hPS, hlt⟩ ↦ ⟨hPS, hlt hPS⟩, fun ⟨hPS, hlt⟩ ↦ ⟨hPS, fun _ ↦ hlt⟩⟩
  have hHS : ∀ t, (H t : Set (Place k F)) ⊆ S := fun t P hP ↦ ((hmem_H t P).mp hP).1
  let E_T : Set (Fin d → ↥(holomorphyRing S)) := {a | localHitMap S d U a = (T : Set (Place k F))}
  let w_seq : ℕ → ℝ := fun t ↦ (∏ P ∈ T, s P) * ∏ P ∈ H t \ T, (1 - s P)
  have hw_tendsto : Filter.Tendsto w_seq Filter.atTop (𝓝 (micheliAtomWeight hF S d U T)) := by
    let ι := {P : Place k F // P ∈ S ∧ P ∉ T}
    have hmult := micheli_multipliable_one_sub hF hS_ne_univ d hU_meas hU_bd hTail T
    let φ : ℕ → Finset ι := fun t ↦ (H t).subtype fun P ↦ P ∈ S ∧ P ∉ T
    have hφ_atTop : Filter.Tendsto φ Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro K
      refine ⟨K.sup (fun P ↦ P.1.degree) + 1, fun t ht P hPK ↦ ?_⟩; rw [Finset.mem_subtype]
      exact (hmem_H t P.1).mpr ⟨P.2.1,
        (Finset.le_sup (f := fun Q : ι ↦ Q.1.degree) hPK).trans_lt (by omega)⟩
    have hprod_eq : ∀ t, (∏ P ∈ φ t, (1 - s P.1)) = ∏ P ∈ H t \ T, (1 - s P) := fun t ↦ by
      rw [Finset.prod_subtype_eq_prod_filter (f := fun P ↦ 1 - s P) (s := H t)
        (p := fun P ↦ P ∈ S ∧ P ∉ T)]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext P; simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨hP, _, hnot⟩ ↦ ⟨hP, hnot⟩, fun ⟨hP, hnot⟩ ↦ ⟨hP, hHS t hP, hnot⟩⟩
    have htail_prod : Filter.Tendsto (fun t ↦ ∏ P ∈ H t \ T, (1 - s P)) Filter.atTop
        (𝓝 (∏' P : ι, (1 - s P.1))) := (hmult.hasProd.comp hφ_atTop).congr fun t ↦ hprod_eq t
    simpa only [micheliAtomWeight_def, w_seq, s] using htail_prod.const_mul (∏ P ∈ T, s P)
  let t₀ := T.sup Place.degree + 1
  have hbounds : ∀ t ≥ t₀,
      w_seq t - upperDensity S d (localTailSet S d U t) ≤ lowerDensity S d E_T ∧
        upperDensity S d E_T ≤ w_seq t := by
    intro t _
    have hdiff_S : ((H t \ T : Finset (Place k F)) : Set (Place k F)) ⊆ S :=
      (Finset.coe_subset.mpr Finset.sdiff_subset).trans (hHS t)
    let C_t : Set (Fin d → ↥(holomorphyRing S)) := {a | (∀ (P : Place k F) (hP : P ∈ T),
          holomorphyToCompletionIntegersTuple (hTS hP) d a ∈ U P) ∧
        (∀ (P : Place k F) (hP : P ∈ H t \ T),
          holomorphyToCompletionIntegersTuple (hdiff_S hP) d a ∉ U P)}
    have hden_Ct := hasNaturalDensity_finite_signature hF hS_ne_univ T (H t \ T)
      Finset.disjoint_sdiff hTS hdiff_S d (fun P hP ↦ hU_meas P (hdiff_S hP))
      (fun P hP ↦ hU_bd P (hTS hP)) (fun P hP ↦ hU_bd P (hdiff_S hP))
    have hE_sub_C : E_T ⊆ C_t := fun a ha ↦ by
      have haEq : localHitMap S d U a = (T : Set (Place k F)) := ha
      refine ⟨fun P hPT ↦ ?_, fun P hPdiff hUP ↦ ?_⟩
      · obtain ⟨_, hUP⟩ := (show P ∈ localHitMap S d U a from haEq ▸ hPT); exact hUP
      · exact (Finset.mem_sdiff.mp hPdiff).2 (show P ∈ (T : Set (Place k F)) from
          haEq ▸ ⟨hdiff_S hPdiff, hUP⟩)
    have hC_sub_union : C_t ⊆ E_T ∪ localTailSet S d U t := fun a ⟨hin, hout⟩ ↦ by
      by_cases htail : a ∈ localTailSet S d U t
      · exact Or.inr htail
      · refine Or.inl (Set.ext fun P ↦ ?_); simp only [mem_localHitMap_iff, Finset.mem_coe]
        refine ⟨fun ⟨hPS, hUP⟩ ↦ ?_, fun hPT ↦ ⟨hTS hPT, hin P hPT⟩⟩
        have hlt : P.degree < t := by by_contra hge; exact htail ⟨P, ⟨hPS, not_lt.mp hge⟩, hUP⟩
        by_contra hnotT
        exact hout P (Finset.mem_sdiff.mpr ⟨(hmem_H t P).mpr ⟨hPS, hlt⟩, hnotT⟩) hUP
    have hup : upperDensity S d E_T ≤ w_seq t :=
      (upperDensity_mono hF hE_sub_C).trans_eq hden_Ct.upperDensity_eq
    have hlow_step : w_seq t ≤ upperDensity S d (localTailSet S d U t) + lowerDensity S d E_T :=
      calc w_seq t = lowerDensity S d C_t := hden_Ct.lowerDensity_eq.symm
        _ ≤ lowerDensity S d (E_T ∪ localTailSet S d U t) := lowerDensity_mono hF hC_sub_union
        _ ≤ Filter.liminf (boxDensityRatio S d (localTailSet S d U t) + boxDensityRatio S d E_T)
              Filter.atTop :=
            Filter.liminf_le_liminf (Filter.Eventually.of_forall fun D ↦ by
              simpa only [Pi.add_apply, add_comm] using
                boxDensityRatio_union_le hF S d E_T (localTailSet S d U t) D)
              (isBoundedUnder_ge_boxDensityRatio S d (E_T ∪ localTailSet S d U t))
              (isBoundedUnder_le_add_boxDensityRatio hF S d
                (localTailSet S d U t) E_T).isCobounded_ge
        _ ≤ upperDensity S d (localTailSet S d U t) + lowerDensity S d E_T :=
            liminf_add_le
              (isBoundedUnder_ge_boxDensityRatio S d (localTailSet S d U t))
              (isBoundedUnder_le_boxDensityRatio hF S d (localTailSet S d U t))
              (isBoundedUnder_ge_boxDensityRatio S d E_T)
              (isCoboundedUnder_ge_boxDensityRatio hF S d E_T)
    exact ⟨by linarith, hup⟩
  have hup_le : upperDensity S d E_T ≤ micheliAtomWeight hF S d U T :=
    ge_of_tendsto hw_tendsto (Filter.eventually_atTop.mpr ⟨t₀, fun t ht ↦ (hbounds t ht).2⟩)
  have hlow_ge : micheliAtomWeight hF S d U T ≤ lowerDensity S d E_T := by
    have hsub_tendsto : Filter.Tendsto (fun t ↦ w_seq t - upperDensity S d (localTailSet S d U t))
        Filter.atTop (𝓝 (micheliAtomWeight hF S d U T)) := by
      simpa only [sub_zero] using hw_tendsto.sub hTail
    exact le_of_tendsto hsub_tendsto (Filter.eventually_atTop.mpr ⟨t₀, fun t ht ↦ (hbounds t ht).1⟩)
  exact tendsto_of_le_liminf_of_limsup_le hlow_ge hup_le
    (isBoundedUnder_le_boxDensityRatio hF S d E_T) (isBoundedUnder_ge_boxDensityRatio S d E_T)

/-- Under the tail-vanishing hypothesis, the set of tuples belonging to `U P` for infinitely many
places `P ∈ S` has natural density `0`. -/
theorem micheli_hasNaturalDensity_infinite_eq_zero [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ}
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hTail : Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (localTailSet S d U t))
      Filter.atTop (𝓝 0)) :
    HasNaturalDensity S d {a | (localHitMap S d U a).Infinite} 0 := by
  have hsub : ∀ t : ℕ, {a | (localHitMap S d U a).Infinite} ⊆ localTailSet S d U t := by
    intro t a ha
    have hnot : ¬ localHitMap S d U a ⊆ S \ placesOfDegreeGe S t :=
      fun h ↦ ha ((finite_diff_placesOfDegreeGe hF S t).subset h)
    obtain ⟨P, ⟨hPS, hUP⟩, hPnot⟩ := Set.not_subset.mp hnot
    have hPt : P ∈ placesOfDegreeGe S t := by by_contra hnt; exact hPnot ⟨hPS, hnt⟩
    exact ⟨P, hPt, hUP⟩
  have hle : upperDensity S d {a | (localHitMap S d U a).Infinite} ≤ 0 :=
    ge_of_tendsto hTail (Filter.Eventually.of_forall fun t ↦ upperDensity_mono hF (hsub t))
  exact hasNaturalDensity_of_upperDensity_eq_zero hF
    (le_antisymm hle (upperDensity_nonneg hF S d _))

/-- Under Micheli's hypotheses, the atomic weights `micheliAtomWeight hF S d U T` over all finite
subsets `T ⊆ S` sum unconditionally to `1`. -/
theorem micheli_hasSum_atomWeight [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ S, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ S, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (hTail : Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (localTailSet S d U t))
      Filter.atTop (𝓝 0)) :
    HasSum (fun T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S} ↦
      micheliAtomWeight hF S d U T.1) 1 := by
  classical
  let ℐ := {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S}
  let w : ℐ → ℝ := fun T ↦ micheliAtomWeight hF S d U T.1
  let E : ℐ → Set (Fin d → ↥(holomorphyRing S)) :=
    fun T ↦ {a | localHitMap S d U a = (T.1 : Set (Place k F))}
  have hdisj_all : Pairwise (Function.onFun Disjoint E) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ ha₁ ha₂ ↦ hne (Subtype.ext (Finset.coe_inj.mp (ha₁.symm.trans ha₂)))
  have hfin_le_one : ∀ ℰ : Finset ℐ, ∑ T ∈ ℰ, w T ≤ 1 := fun ℰ ↦
    (HasNaturalDensity.biUnion_finset hF ℰ (fun _ _ _ _ hne ↦ hdisj_all hne)
      (fun T _ ↦ micheli_hasNaturalDensity_singleton_finset
        hF hS_ne_univ d hU_meas hU_bd hTail T.1 T.2)).le_one hF
  have hw_nn : ∀ T : ℐ, 0 ≤ w T := fun T ↦ micheliAtomWeight_nonneg hF S d U T.1
  have hw_sum : Summable w := summable_of_sum_le hw_nn hfin_le_one
  have htsum_le : ∑' T : ℐ, w T ≤ 1 := hw_sum.tsum_le_of_sum_le hfin_le_one
  have hone_le : 1 ≤ ∑' T : ℐ, w T := by
    have hbound : ∀ t : ℕ, 1 - upperDensity S d (localTailSet S d U t) ≤ ∑' T : ℐ, w T := by
      intro t
      let H_t : Finset (Place k F) := (finite_diff_placesOfDegreeGe hF S t).toFinset
      have hHt_S : (H_t : Set (Place k F)) ⊆ S := fun P hP ↦
        ((finite_diff_placesOfDegreeGe hF S t).mem_toFinset.mp hP).1
      let emb : {T : Finset (Place k F) // T ∈ H_t.powerset} → ℐ := fun T ↦
        ⟨T.1, (Finset.coe_subset.mpr (Finset.mem_powerset.mp T.2)).trans hHt_S⟩
      have hemb_inj : Function.Injective emb := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        injection h with h1; exact Subtype.ext h1
      let ℰ_t : Finset ℐ := Finset.univ.map ⟨emb, hemb_inj⟩
      have hcov : (Set.univ : Set (Fin d → ↥(holomorphyRing S))) ⊆
          (⋃ T ∈ ℰ_t, E T) ∪ localTailSet S d U t := fun a _ ↦ by
        by_cases htail : a ∈ localTailSet S d U t
        · exact Or.inr htail
        · refine Or.inl ?_
          let T₀ : Finset (Place k F) := H_t.filter fun P ↦ P ∈ localHitMap S d U a
          refine Set.mem_biUnion
            (Finset.mem_map.mpr ⟨⟨T₀, Finset.mem_powerset.mpr (Finset.filter_subset _ H_t)⟩,
              Finset.mem_univ _, rfl⟩) ?_
          change localHitMap S d U a = (T₀ : Set (Place k F))
          ext P; simp only [T₀, Finset.mem_coe, Finset.mem_filter]
          refine ⟨fun hPhit ↦ ⟨?_, hPhit⟩, fun ⟨_, hPhit⟩ ↦ hPhit⟩
          obtain ⟨hPS, hUP⟩ := hPhit
          exact (finite_diff_placesOfDegreeGe hF S t).mem_toFinset.mpr
            ⟨hPS, fun hPt ↦ htail ⟨P, hPt, hUP⟩⟩
      have hden_Et := HasNaturalDensity.biUnion_finset hF ℰ_t (fun _ _ _ _ hne ↦ hdisj_all hne)
        (fun T _ ↦ micheli_hasNaturalDensity_singleton_finset
          hF hS_ne_univ d hU_meas hU_bd hTail T.1 T.2)
      have h1 : (1 : ℝ) ≤ (∑ T ∈ ℰ_t, w T) + upperDensity S d (localTailSet S d U t) :=
        calc (1 : ℝ) = upperDensity S d Set.univ := (upperDensity_univ hF S d).symm
          _ ≤ upperDensity S d ((⋃ T ∈ ℰ_t, E T) ∪ localTailSet S d U t) :=
              upperDensity_mono hF hcov
          _ ≤ upperDensity S d (⋃ T ∈ ℰ_t, E T) + upperDensity S d (localTailSet S d U t) :=
              upperDensity_union_le hF S d _ _
          _ = (∑ T ∈ ℰ_t, w T) + upperDensity S d (localTailSet S d U t) := by
              rw [hden_Et.upperDensity_eq]
      have hsum_le_tsum := hw_sum.sum_le_tsum ℰ_t fun T _ ↦ hw_nn T; linarith
    have htend : Filter.Tendsto (fun t ↦ 1 - upperDensity S d (localTailSet S d U t))
        Filter.atTop (𝓝 1) := by simpa only [sub_zero] using tendsto_const_nhds.sub hTail
    exact le_of_tendsto htend (Filter.Eventually.of_forall hbound)
  exact (le_antisymm htsum_le hone_le) ▸ hw_sum.hasSum

/-- Total-mass identity `∑' T : {T : Finset (Place k F) // ↑T ⊆ S}, micheliAtomWeight ... = 1`. -/
theorem micheli_tsum_atomWeight_eq_one [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ S, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ S, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (hTail : Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (localTailSet S d U t))
      Filter.atTop (𝓝 0)) :
    (∑' T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S},
      micheliAtomWeight hF S d U T.1) = 1 :=
  (micheli_hasSum_atomWeight hF hS_ne_univ d hU_meas hU_bd hTail).tsum_eq

private theorem summable_indicator_atomWeight [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ S, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ S, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (hTail : Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (localTailSet S d U t))
      Filter.atTop (𝓝 0))
    (A : Set {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S}) :
    Summable (Set.indicator A fun T ↦ micheliAtomWeight hF S d U T.1) := Summable.of_nonneg_of_le
    (fun T ↦ Set.indicator_nonneg (fun _ _ ↦ micheliAtomWeight_nonneg ..) T)
    (fun T ↦ Set.indicator_le_self' (fun _ _ ↦ micheliAtomWeight_nonneg ..) T)
    (micheli_hasSum_atomWeight hF hS_ne_univ d hU_meas hU_bd hTail).summable

private theorem le_lowerDensity_preimage_localHitMap [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ S, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ S, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (hTail : Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (localTailSet S d U t))
      Filter.atTop (𝓝 0)) (Γ : Set (Set (Place k F))) :
    (∑' T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S ∧ (T : Set (Place k F)) ∈ Γ},
        micheliAtomWeight hF S d U T.1) ≤
      lowerDensity S d (localHitMap S d U ⁻¹' Γ) := by
  classical
  let ℐ := {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S}
  let ℐ_Γ := {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S ∧ (T : Set (Place k F)) ∈ Γ}
  let E : ℐ_Γ → Set (Fin d → ↥(holomorphyRing S)) :=
    fun T ↦ {a | localHitMap S d U a = (T.1 : Set (Place k F))}
  let w : ℐ → ℝ := fun T ↦ micheliAtomWeight hF S d U T.1
  have hw_sum : Summable w :=
    (micheli_hasSum_atomWeight hF hS_ne_univ d hU_meas hU_bd hTail).summable
  let incl : ℐ_Γ → ℐ := fun T ↦ ⟨T.1, T.2.1⟩
  have hincl : Function.Injective incl := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    injection h with h1; exact Subtype.ext h1
  have hw_Γ_sum : Summable (w ∘ incl) := hw_sum.comp_injective hincl
  have hfin_le : ∀ ℰ : Finset ℐ_Γ,
      ∑ T ∈ ℰ, (w ∘ incl) T ≤ lowerDensity S d (localHitMap S d U ⁻¹' Γ) := by
    intro ℰ
    have hdisj : (ℰ : Set ℐ_Γ).PairwiseDisjoint E := fun _ _ _ _ hne ↦ Set.disjoint_left.mpr
      fun _ ha₁ ha₂ ↦ hne (Subtype.ext (Finset.coe_inj.mp (ha₁.symm.trans ha₂)))
    have hden := HasNaturalDensity.biUnion_finset hF ℰ hdisj
      (fun T _ ↦ micheli_hasNaturalDensity_singleton_finset
        hF hS_ne_univ d hU_meas hU_bd hTail T.1 T.2.1)
    have hsub : (⋃ T ∈ ℰ, E T) ⊆ localHitMap S d U ⁻¹' Γ := fun a ha ↦ by
      obtain ⟨T, _, haT⟩ := Set.mem_iUnion₂.mp ha
      change localHitMap S d U a ∈ Γ; rw [haT]; exact T.2.2
    have hsum_eq : ∑ T ∈ ℰ, (w ∘ incl) T = ∑ T ∈ ℰ, micheliAtomWeight hF S d U T.1 := rfl
    rw [hsum_eq, ← hden.lowerDensity_eq]; exact lowerDensity_mono hF hsub
  exact le_of_tendsto hw_Γ_sum.hasSum (Filter.Eventually.of_forall hfin_le)

private theorem tsum_finset_mem_eq_tsum_indicator [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)) (Γ : Set (Set (Place k F))) :
    (∑' T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S ∧ (T : Set (Place k F)) ∈ Γ},
        micheliAtomWeight hF S d U T.1) =
      ∑' T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S},
        Set.indicator {T | (T.1 : Set (Place k F)) ∈ Γ}
          (fun T ↦ micheliAtomWeight hF S d U T.1) T := by
  let ℐ := {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S}
  let A : Set ℐ := {T | (T.1 : Set (Place k F)) ∈ Γ}
  let e : ↥A ≃ {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S ∧ (T : Set (Place k F)) ∈ Γ} :=
    { toFun := fun T ↦ ⟨T.1.1, T.1.2, T.2⟩, invFun := fun T ↦ ⟨⟨T.1, T.2.1⟩, T.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  exact (e.tsum_eq (fun T ↦ micheliAtomWeight hF S d U T.1)).symm.trans
    (tsum_subtype A (fun T : ℐ ↦ micheliAtomWeight hF S d U T.1))

private theorem tsum_atomWeight_split [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ S, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ S, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (hTail : Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (localTailSet S d U t))
      Filter.atTop (𝓝 0)) (Γ : Set (Set (Place k F))) :
    (∑' T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S ∧ (T : Set (Place k F)) ∈ Γ},
        micheliAtomWeight hF S d U T.1) +
      (∑' T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S ∧ (T : Set (Place k F)) ∈ Γᶜ},
        micheliAtomWeight hF S d U T.1) = 1 := by
  let ℐ := {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S}
  let w : ℐ → ℝ := fun T ↦ micheliAtomWeight hF S d U T.1
  let A : Set ℐ := {T | (T.1 : Set (Place k F)) ∈ Γ}
  have hw := micheli_hasSum_atomWeight hF hS_ne_univ d hU_meas hU_bd hTail
  have hA_sum := summable_indicator_atomWeight hF hS_ne_univ d hU_meas hU_bd hTail A
  have hAc_sum := summable_indicator_atomWeight hF hS_ne_univ d hU_meas hU_bd hTail Aᶜ
  rw [tsum_finset_mem_eq_tsum_indicator hF S d U Γ, tsum_finset_mem_eq_tsum_indicator hF S d U Γᶜ]
  change (∑' T : ℐ, Set.indicator A w T) + (∑' T : ℐ, Set.indicator Aᶜ w T) = 1
  rw [← hA_sum.tsum_add hAc_sum]
  have hpt : (fun T : ℐ ↦ Set.indicator A w T + Set.indicator Aᶜ w T) = w :=
    Set.indicator_self_add_compl A w
  rw [hpt]; exact hw.tsum_eq

/-- Micheli's local-to-global principle, part (ii): for **every** subset
`Γ ⊆ Set (Place k F)`, the preimage `localHitMap S d U ⁻¹' Γ` has natural density equal to the
sum of `micheliAtomWeight hF S d U T` over all finite subsets `T ⊆ S` belonging to `Γ`. -/
theorem micheli_hasNaturalDensity_preimage [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ S, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ S, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (hTail : Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (localTailSet S d U t))
      Filter.atTop (𝓝 0)) (Γ : Set (Set (Place k F))) :
    HasNaturalDensity S d (localHitMap S d U ⁻¹' Γ)
      (∑' T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S ∧ (T : Set (Place k F)) ∈ Γ},
        micheliAtomWeight hF S d U T.1) := by
  have hsplit := tsum_atomWeight_split hF hS_ne_univ d hU_meas hU_bd hTail Γ
  have hlow := le_lowerDensity_preimage_localHitMap hF hS_ne_univ d hU_meas hU_bd hTail Γ
  have hlow_c := le_lowerDensity_preimage_localHitMap hF hS_ne_univ d hU_meas hU_bd hTail Γᶜ
  rw [Set.preimage_compl, lowerDensity_compl hF] at hlow_c
  have hup : upperDensity S d (localHitMap S d U ⁻¹' Γ) ≤
      ∑' T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S ∧ (T : Set (Place k F)) ∈ Γ},
        micheliAtomWeight hF S d U T.1 := by linarith
  exact tendsto_of_le_liminf_of_limsup_le hlow hup
    (isBoundedUnder_le_boxDensityRatio hF S d _) (isBoundedUnder_ge_boxDensityRatio S d _)

/-- The purely atomic probability measure `ν` on `Set (Place k F)` (equipped with the discrete
power-set σ-algebra `⊤`) induced by Micheli's local-to-global principle, supported on finite
subsets of `S` with weights `micheliAtomWeight hF S d U T`. -/
noncomputable def micheliMeasure [Finite k] (hF : IsFunctionField k F) (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)) :
    Measure[⊤] (Set (Place k F)) :=
  @Measure.sum (Set (Place k F)) {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S} ⊤
    fun T ↦ ENNReal.ofReal (micheliAtomWeight hF S d U T.1) •
      @Measure.dirac (Set (Place k F)) ⊤ (T.1 : Set (Place k F))

/-- Unfolding lemma for `micheliMeasure`. -/
theorem micheliMeasure_def [Finite k] (hF : IsFunctionField k F) (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)) : micheliMeasure hF S d U =
      @Measure.sum (Set (Place k F)) {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S} ⊤
        fun T ↦ ENNReal.ofReal (micheliAtomWeight hF S d U T.1) •
          @Measure.dirac (Set (Place k F)) ⊤ (T.1 : Set (Place k F)) := by rfl

private theorem micheliMeasure_apply_ennreal [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)) (Γ : Set (Set (Place k F))) :
    micheliMeasure hF S d U Γ =
      ∑' T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S},
        Set.indicator Γ (fun _ ↦ ENNReal.ofReal (micheliAtomWeight hF S d U T.1))
          (T.1 : Set (Place k F)) := by
  classical
  let _ : MeasurableSpace (Set (Place k F)) := ⊤
  have hmΓ : MeasurableSet Γ := trivial
  rw [micheliMeasure_def, Measure.sum_apply _ hmΓ]
  refine tsum_congr fun T ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hmΓ, smul_eq_mul, Set.indicator, Set.indicator]
  split_ifs <;> simp

/-- Under Micheli's hypotheses, `micheliMeasure hF S d U` is a probability measure on the discrete
σ-algebra `⊤` of `Set (Place k F)`. -/
theorem isProbabilityMeasure_micheliMeasure [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ S, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ S, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (hTail : Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (localTailSet S d U t))
      Filter.atTop (𝓝 0)) :
    @IsProbabilityMeasure (Set (Place k F)) ⊤ (micheliMeasure hF S d U) := by
  let _ : MeasurableSpace (Set (Place k F)) := ⊤; refine ⟨?_⟩
  rw [micheliMeasure_apply_ennreal]
  let w : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S} → ℝ :=
    fun T ↦ micheliAtomWeight hF S d U T.1
  have h1 : (∑' T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S},
      Set.indicator Set.univ (fun _ ↦ ENNReal.ofReal (w T)) (T.1 : Set (Place k F))) =
      ∑' T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S}, ENNReal.ofReal (w T) := by
    simp only [Set.indicator_univ]
  have hw := micheli_hasSum_atomWeight hF hS_ne_univ d hU_meas hU_bd hTail
  have hw_nn : ∀ T : {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S}, 0 ≤ w T :=
    fun T ↦ micheliAtomWeight_nonneg hF S d U T.1
  rw [h1, ← ENNReal.ofReal_tsum_of_nonneg hw_nn hw.summable, hw.tsum_eq, ENNReal.ofReal_one]

/-- Under Micheli's hypotheses, `(micheliMeasure hF S d U Γ).toReal` equals the natural density
`naturalDensity S d (localHitMap S d U ⁻¹' Γ)` for every subset `Γ ⊆ Set (Place k F)`. -/
theorem micheliMeasure_apply [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ)
    {U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)}
    (hU_meas : ∀ P ∈ S, MeasurableSet (U P))
    (hU_bd : ∀ P ∈ S, placeProductHaarMeasure hF P d (frontier (U P)) = 0)
    (hTail : Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (localTailSet S d U t))
      Filter.atTop (𝓝 0)) (Γ : Set (Set (Place k F))) :
    (micheliMeasure hF S d U Γ).toReal = naturalDensity S d (localHitMap S d U ⁻¹' Γ) := by
  classical
  let ℐ := {T : Finset (Place k F) // (T : Set (Place k F)) ⊆ S}
  let A : Set ℐ := {T | (T.1 : Set (Place k F)) ∈ Γ}
  let w : ℐ → ℝ := fun T ↦ micheliAtomWeight hF S d U T.1
  have hA_nn : ∀ T : ℐ, 0 ≤ Set.indicator A w T :=
    fun T ↦ Set.indicator_nonneg (fun _ _ ↦ micheliAtomWeight_nonneg ..) T
  have hA_sum := summable_indicator_atomWeight hF hS_ne_univ d hU_meas hU_bd hTail A
  have hterm : ∀ T : ℐ, Set.indicator Γ (fun _ ↦ ENNReal.ofReal (micheliAtomWeight hF S d U T.1))
        (T.1 : Set (Place k F)) = ENNReal.ofReal (Set.indicator A w T) := fun T ↦ by
    by_cases hT : (T.1 : Set (Place k F)) ∈ Γ <;> simp [A, w, hT]
  rw [micheliMeasure_apply_ennreal]; simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hA_nn hA_sum, ENNReal.toReal_ofReal (tsum_nonneg hA_nn),
    (micheli_hasNaturalDensity_preimage hF hS_ne_univ d hU_meas hU_bd hTail Γ).naturalDensity_eq,
    tsum_finset_mem_eq_tsum_indicator hF S d U Γ]

/-- `micheliMeasure` assigns measure `0` to the collection of infinite sets of places. -/
@[simp]
theorem micheliMeasure_infinite_eq_zero [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ)
    (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers)) :
    micheliMeasure hF S d U {A | A.Infinite} = 0 := by
  rw [micheliMeasure_apply_ennreal]
  refine (tsum_eq_zero_iff (α := ℝ≥0∞)).mpr fun T ↦ Set.indicator_of_notMem ?_ _
  change ¬(T.1 : Set (Place k F)).Infinite; exact fun hinf ↦ hinf T.1.finite_toSet

/-- For every finite subset `T ⊆ S`, `(micheliMeasure hF S d U {↑T}).toReal` equals
`micheliAtomWeight hF S d U T`. -/
@[simp]
theorem micheliMeasure_singleton_finset [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (d : ℕ) (U : ∀ P : Place k F, Set (Fin d → P.completionPlace.integers))
    {T : Finset (Place k F)} (hTS : (T : Set (Place k F)) ⊆ S) :
    (micheliMeasure hF S d U {(T : Set (Place k F))}).toReal = micheliAtomWeight hF S d U T := by
  classical
  rw [micheliMeasure_apply_ennreal]
  let T₀ : {T' : Finset (Place k F) // (T' : Set (Place k F)) ⊆ S} := ⟨T, hTS⟩
  have hterm : ∀ T' : {T' : Finset (Place k F) // (T' : Set (Place k F)) ⊆ S},
      Set.indicator ({(T : Set (Place k F))} : Set (Set (Place k F)))
        (fun _ ↦ ENNReal.ofReal (micheliAtomWeight hF S d U T'.1)) (T'.1 : Set (Place k F)) =
      if T' = T₀ then ENNReal.ofReal (micheliAtomWeight hF S d U T'.1) else 0 := fun T' ↦ by
    rw [Set.indicator]
    have hiff : (T'.1 : Set (Place k F)) ∈ ({(T : Set (Place k F))} : Set (Set (Place k F))) ↔
        T' = T₀ := by
      rw [Set.mem_singleton_iff, Finset.coe_inj]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simp [hiff]
  simp_rw [hterm]; rw [tsum_ite_eq, ENNReal.toReal_ofReal (micheliAtomWeight_nonneg hF S d U T)]

end MicheliLocalToGlobal

end

end PaperLib.FunctionFieldDensity
