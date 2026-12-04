/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.FieldTheory.FunctionField.AffineModel.SInteger
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm

/-!
# Local Haar Measures, Holomorphy Rings, and Riemann–Roch Congruence Counting

This module develops local measure-theoretic, ring-theoretic, and global Riemann–Roch congruence
counting infrastructure for a global function field `F / k` over a finite constant field `k`
(without assuming `k` is algebraically closed in `F`), under standard Lean axioms.

## Main definitions

* `PaperLib.FunctionFieldDensity.instIsTopologicalRingCompletionIntegers`,
  `PaperLib.FunctionFieldDensity.instMeasurableSpaceCompletionIntegers`,
  `PaperLib.FunctionFieldDensity.instBorelSpaceCompletionIntegers`: topological ring and Borel
  structures on `P.completionPlace.integers`.
* `PaperLib.FunctionFieldDensity.completionIdealPow`: powers of the maximal ideal in
  `P.completionPlace.integers`.
* `PaperLib.FunctionFieldDensity.placeHaarMeasure`,
  `PaperLib.FunctionFieldDensity.placeProductHaarMeasure`: normalized additive Haar probability
  measures on `P.completionPlace.integers` and `Fin d → P.completionPlace.integers`.
* `PaperLib.FunctionFieldDensity.IsCylinderAtLevel`: level-`e` cylinder subsets.
* `PaperLib.FunctionFieldDensity.holomorphyToCompletionIntegers`,
  `PaperLib.FunctionFieldDensity.holomorphyToCompletionIntegersTuple`,
  `PaperLib.FunctionFieldDensity.holomorphyToResidueField`,
  `PaperLib.FunctionFieldDensity.holomorphyCenterIdeal`,
  `PaperLib.FunctionFieldDensity.holomorphyQuotientEquivResidueField`,
  `PaperLib.FunctionFieldDensity.riemannRochReduction`: holomorphy embeddings, residue maps,
  and congruence reduction.

## Main results

* **Local Haar measures and cylinders**:
  `PaperLib.FunctionFieldDensity.compactSpace_completionIntegers`,
  `PaperLib.FunctionFieldDensity.secondCountableTopology_completionIntegers`,
  `PaperLib.FunctionFieldDensity.isClopen_completionIdealPow`,
  `PaperLib.FunctionFieldDensity.natCard_quotient_completionIdealPow`,
  `PaperLib.FunctionFieldDensity.placeHaarMeasure_completionIdealPow`,
  `PaperLib.FunctionFieldDensity.placeHaarMeasure_coset_completionIdealPow`,
  `PaperLib.FunctionFieldDensity.placeProductHaarMeasure_coset_completionIdealPow`,
  `PaperLib.FunctionFieldDensity.placeProductHaarMeasure_map_continuousAddEquiv`,
  `PaperLib.FunctionFieldDensity.placeProductHaarMeasure_image_continuousAddEquiv`,
  `PaperLib.FunctionFieldDensity.isClopen_of_isCylinderAtLevel`,
  `PaperLib.FunctionFieldDensity.exists_isCylinderAtLevel_sandwich`.
* **Holomorphy ring and residue fields**:
  `PaperLib.FunctionFieldDensity.isDedekindDomain_holomorphyRing`,
  `PaperLib.FunctionFieldDensity.holomorphyToCompletionIntegers_apply`,
  `PaperLib.FunctionFieldDensity.holomorphyToResidueField_surjective`,
  `PaperLib.FunctionFieldDensity.natCard_residueField`.
* **Riemann–Roch congruence counting and zeta convergence**:
  `PaperLib.FunctionFieldDensity.natCard_riemannRochSpace`,
  `PaperLib.FunctionFieldDensity.dim_le_max_zero_degree_add_finrank`,
  `PaperLib.FunctionFieldDensity.exists_deg_bound_riemannRoch`,
  `PaperLib.FunctionFieldDensity.exists_deg_bound_dim_sub`,
  `PaperLib.FunctionFieldDensity.ker_riemannRochReduction`,
  `PaperLib.FunctionFieldDensity.surjective_riemannRochReduction_of_deg_ge`,
  `PaperLib.FunctionFieldDensity.card_riemannRochTuple_preimage_cylinders`,
  `PaperLib.FunctionFieldDensity.sum_degree_mul_ord_le_degree_of_mem_riemannRochSpace`,
  `PaperLib.FunctionFieldDensity.card_places_deg_gt_of_mem_riemannRochSpace`,
  `PaperLib.FunctionFieldDensity.summable_inv_card_pow_mul_degree`.

## References

* M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer, 2002,
  DOI `10.1007/978-1-4757-6046-0`, ISBN `978-1-4419-2954-9`.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, GTM 254, Springer, 2009,
  DOI `10.1007/978-3-540-76878-4`, ISBN `978-3-540-76877-7`.
* J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979,
  DOI `10.1007/978-1-4757-5673-9`, ISBN `978-1-4757-5675-3`.
* T. Ekedahl, *An Infinite Version of the Chinese Remainder Theorem*,
  Comment. Math. Univ. St. Paul. (1991).
* B. Poonen, *Squarefree values of multivariable polynomials*, Duke Math. J. 118 (2003),
  353-373, DOI `10.1215/s0012-7094-03-11826-8`.
-/

open MeasureTheory Set Topology TauCeti
open scoped ENNReal WithZero BigOperators IntermediateField

namespace PaperLib.FunctionFieldDensity

public section

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Part 1: Local completion topology, Borel structure, and normalized Haar measure -/

section LocalHaar

/-- The completed valuation ring `P.completionPlace.integers` inherits a topological ring
structure from `P.Completion`. -/
scoped instance instIsTopologicalRingCompletionIntegers (P : Place k F) :
    IsTopologicalRing P.completionPlace.integers :=
  inferInstanceAs (IsTopologicalRing P.completionPlace.integers.toSubring)

/-- The Borel measurable space on the ring of integers `P.completionPlace.integers` of the
completion at a place `P`. -/
noncomputable scoped instance instMeasurableSpaceCompletionIntegers (P : Place k F) :
    MeasurableSpace P.completionPlace.integers :=
  borel P.completionPlace.integers

/-- The measurable space on `P.completionPlace.integers` is the Borel σ-algebra. -/
scoped instance instBorelSpaceCompletionIntegers (P : Place k F) :
    BorelSpace P.completionPlace.integers :=
  ⟨rfl⟩

/-- The `e`-th power of the maximal ideal in the completed valuation ring
`P.completionPlace.integers`. -/
noncomputable def completionIdealPow (P : Place k F) (e : ℕ) :
    Ideal P.completionPlace.integers :=
  IsLocalRing.maximalIdeal P.completionPlace.integers ^ e

/-- Unfolding lemma for `completionIdealPow`. -/
theorem completionIdealPow_def (P : Place k F) (e : ℕ) :
    completionIdealPow P e = IsLocalRing.maximalIdeal P.completionPlace.integers ^ e := by
  rfl

@[simp]
theorem completionIdealPow_zero (P : Place k F) : completionIdealPow P 0 = ⊤ := by
  simp [completionIdealPow]

@[simp]
theorem completionIdealPow_one (P : Place k F) :
    completionIdealPow P 1 = IsLocalRing.maximalIdeal P.completionPlace.integers := by
  simp [completionIdealPow]

/-- Membership in `completionIdealPow P e` corresponds to membership in the `e`-th filtration
step of the completion place. -/
theorem mem_completionIdealPow_iff_coe_mem_filtration (P : Place k F) (e : ℕ)
    (x : P.completionPlace.integers) :
    x ∈ completionIdealPow P e ↔ (x : P.Completion) ∈ P.completionPlace.filtration e :=
  P.completionPlace.mem_maximalIdeal_pow_iff_coe_mem_filtration e x

/-- Membership in `completionIdealPow P e` expressed via `Valued.v`. -/
theorem mem_completionIdealPow_iff_valuation_le (P : Place k F) (e : ℕ)
    (x : P.completionPlace.integers) :
    x ∈ completionIdealPow P e ↔ Valued.v (x : P.Completion) ≤ WithZero.exp (-(e : ℤ)) := by
  rw [mem_completionIdealPow_iff_coe_mem_filtration, Place.mem_filtration_iff,
    Place.completionPlace_valuation]

/-- Every power `completionIdealPow P e` is both open and closed in
`P.completionPlace.integers`. -/
theorem isClopen_completionIdealPow (P : Place k F) (e : ℕ) :
    IsClopen (completionIdealPow P e : Set P.completionPlace.integers) := by
  obtain ⟨s, hs0, hs⟩ := P.exists_ne_zero_ord_eq (e : ℤ)
  have hval : Valued.v (P.completionEmbedding s) = WithZero.exp (-(e : ℤ)) := by
    rw [Place.valuation_completionEmbedding, P.valuation_eq_exp_neg_ord hs0, hs]
  have hne : Valued.v.restrict (P.completionEmbedding s) ≠ 0 := by
    rw [ne_eq, Valuation.restrict_eq_zero_iff, Place.valuation_completionEmbedding,
      Valuation.zero_iff]
    exact hs0
  have hEq : (completionIdealPow P e : Set P.completionPlace.integers) =
      Subtype.val ⁻¹' {z : P.Completion |
        Valued.v.restrict z ≤ Valued.v.restrict (P.completionEmbedding s)} := by
    ext x
    simp only [SetLike.mem_coe, mem_completionIdealPow_iff_valuation_le, Set.mem_preimage,
      Set.mem_ofPred_eq, Valuation.restrict_le_iff, hval]
  rw [hEq]
  exact ⟨(Valued.isClosed_closedBall P.Completion _).preimage continuous_subtype_val,
    (Valued.isOpen_closedBall P.Completion hne).preimage continuous_subtype_val⟩

/-- The cardinality of the residue field `P.ResidueField` of a place of an algebraic function field
equals `Nat.card k ^ P.degree`. -/
theorem natCard_residueField (hF : IsFunctionField k F) (P : Place k F) :
    Nat.card P.ResidueField = Nat.card k ^ P.degree := by
  have _ := P.finiteDimensional_residueField hF
  rw [P.degree_eq_finrank]
  exact Module.natCard_eq_pow_finrank

/-- Helper establishing compactness and second countability of `P.completionPlace.integers` via a
compatible `ProperSpace` structure on `P.Completion`. -/
private theorem isCompact_and_secondCountable_completionIntegers [Finite k]
    (hF : IsFunctionField k F) (P : Place k F) :
    IsCompact (P.completionPlace.integers : Set P.Completion) ∧
      SecondCountableTopology P.completionPlace.integers := by
  have _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  have _ : Finite P.ResidueField := Module.finite_of_finite k
  have hsurj : Function.Surjective (Valued.v : Valuation P.Completion ℤᵐ⁰) := fun γ ↦ by
    obtain ⟨x, hx⟩ := P.completionPlace.valuation_surjective γ
    exact ⟨x, by rwa [← P.completionPlace_valuation]⟩
  have _ : Nontrivial (Valued.v : Valuation P.Completion ℤᵐ⁰).valueGroup :=
    Valuation.nontrivial_valueGroup_of_surjective _ hsurj
  let _ : (Valued.v : Valuation P.Completion ℤᵐ⁰).IsRankOneDiscrete :=
    Valuation.IsRankOneDiscrete.mk' _
  let _ : (Valued.v : Valuation P.Completion ℤᵐ⁰).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (by norm_num : (1 : NNReal) < 2)
  let _ : NormedField P.Completion := Valued.toNormedField P.Completion ℤᵐ⁰
  have _ : IsDiscreteValuationRing (Valued.integer P.Completion) :=
    Valuation.valuationSubring_isDiscreteValuationRing (Valued.v : Valuation P.Completion ℤᵐ⁰)
  have hvalEq : Valued.integer P.Completion = P.completionPlace.integers.toSubring := by
    ext x
    simp [Valuation.mem_integer_iff, Place.mem_integers_iff]
  let eInt : P.completionPlace.integers ≃+* Valued.integer P.Completion :=
    (RingEquiv.subringCongr hvalEq).symm
  have _ : Finite (IsLocalRing.ResidueField (Valued.integer P.Completion)) :=
    Finite.of_equiv P.ResidueField
      (P.residueFieldEquivCompletion.toRingEquiv.trans
        (IsLocalRing.ResidueField.mapEquiv eInt)).toEquiv
  have _ : ProperSpace P.Completion := by
    open Valued.integer in
    refine
      (@properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
        P.Completion ℤᵐ⁰ _ _
        (inferInstance : Valued P.Completion ℤᵐ⁰) inferInstance).mpr
        ⟨inferInstance, inferInstance, inferInstance⟩
  have hComp : IsCompact (P.completionPlace.integers : Set P.Completion) := by
    have hBall : (P.completionPlace.integers : Set P.Completion) =
        Metric.closedBall (0 : P.Completion) 1 := by
      ext x
      simp only [SetLike.mem_coe, Place.mem_integers_iff, Place.completionPlace_valuation,
        Metric.mem_closedBall, dist_zero_right, Valued.toNormedField.norm_le_one_iff]
    rw [hBall]
    exact isCompact_closedBall (0 : P.Completion) 1
  exact ⟨hComp, inferInstance⟩

/-- The ring of integers `P.completionPlace.integers` at any place of a global function field is
compact. -/
theorem compactSpace_completionIntegers [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) : CompactSpace P.completionPlace.integers :=
  isCompact_iff_compactSpace.mp (isCompact_and_secondCountable_completionIntegers hF P).1

/-- The ring of integers `P.completionPlace.integers` at any place of a global function field is
second countable. -/
theorem secondCountableTopology_completionIntegers [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) : SecondCountableTopology P.completionPlace.integers :=
  (isCompact_and_secondCountable_completionIntegers hF P).2

/-- The canonical additive Haar probability measure on `P.completionPlace.integers`, normalized
so that the full ring of integers has measure `1`. -/
noncomputable def placeHaarMeasure [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) : Measure P.completionPlace.integers :=
  let _ := compactSpace_completionIntegers hF P
  Measure.addHaarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts P.completionPlace.integers)

/-- Unfolding lemma for `placeHaarMeasure`. -/
theorem placeHaarMeasure_def [Finite k] (hF : IsFunctionField k F) (P : Place k F) :
    placeHaarMeasure hF P =
      let _ := compactSpace_completionIntegers hF P
      Measure.addHaarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts P.completionPlace.integers) := by
  rfl

/-- `placeHaarMeasure hF P` assigns measure `1` to `Set.univ`. -/
@[simp]
theorem placeHaarMeasure_univ [Finite k] (hF : IsFunctionField k F) (P : Place k F) :
    placeHaarMeasure hF P Set.univ = 1 := by
  let _ := compactSpace_completionIntegers hF P
  exact Measure.addHaarMeasure_self
    (K₀ := (⊤ : TopologicalSpace.PositiveCompacts P.completionPlace.integers))

/-- `placeHaarMeasure hF P` is a probability measure. -/
theorem isProbabilityMeasure_placeHaarMeasure [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) : IsProbabilityMeasure (placeHaarMeasure hF P) :=
  ⟨placeHaarMeasure_univ hF P⟩

/-- `placeHaarMeasure hF P` is an additive Haar measure. -/
theorem isAddHaarMeasure_placeHaarMeasure [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) : (placeHaarMeasure hF P).IsAddHaarMeasure := by
  let _ := compactSpace_completionIntegers hF P
  exact Measure.isAddHaarMeasure_addHaarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts P.completionPlace.integers)

/-- The normalized product Haar probability measure on `Fin d → P.completionPlace.integers`. -/
noncomputable def placeProductHaarMeasure [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (d : ℕ) : Measure (Fin d → P.completionPlace.integers) :=
  Measure.pi fun _ : Fin d ↦ placeHaarMeasure hF P

/-- Unfolding lemma for `placeProductHaarMeasure`. -/
theorem placeProductHaarMeasure_def [Finite k] (hF : IsFunctionField k F) (P : Place k F)
    (d : ℕ) :
    placeProductHaarMeasure hF P d = Measure.pi fun _ : Fin d ↦ placeHaarMeasure hF P := by
  rfl

/-- `placeProductHaarMeasure hF P d` assigns measure `1` to `Set.univ`. -/
@[simp]
theorem placeProductHaarMeasure_univ [Finite k] (hF : IsFunctionField k F) (P : Place k F)
    (d : ℕ) : placeProductHaarMeasure hF P d Set.univ = 1 := by
  have _ := isProbabilityMeasure_placeHaarMeasure hF P
  rw [placeProductHaarMeasure_def, Measure.pi_univ]
  simp

/-- `placeProductHaarMeasure hF P d` is a probability measure. -/
theorem isProbabilityMeasure_placeProductHaarMeasure [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (d : ℕ) : IsProbabilityMeasure (placeProductHaarMeasure hF P d) :=
  ⟨placeProductHaarMeasure_univ hF P d⟩

/-- `placeProductHaarMeasure hF P d` is an additive Haar measure on
`Fin d → P.completionPlace.integers`. -/
theorem isAddHaarMeasure_placeProductHaarMeasure [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (d : ℕ) : (placeProductHaarMeasure hF P d).IsAddHaarMeasure := by
  have _ := compactSpace_completionIntegers hF P
  have _ := secondCountableTopology_completionIntegers hF P
  have _ := isProbabilityMeasure_placeHaarMeasure hF P
  have _ := isAddHaarMeasure_placeHaarMeasure hF P
  have _ : IsProbabilityMeasure (placeProductHaarMeasure hF P d) :=
    isProbabilityMeasure_placeProductHaarMeasure hF P d
  rw [placeProductHaarMeasure_def]
  exact ⟨⟩

/-- The quotient `P.completionPlace.integers ⧸ completionIdealPow P e` is `k`-linearly
isomorphic to the filtration quotient `P.completionPlace.filtration 0 / filtration e`. -/
private noncomputable def quotientCompletionIdealPowLinearEquiv (P : Place k F) (e : ℕ) :
    (P.completionPlace.integers ⧸ completionIdealPow P e) ≃ₗ[k]
      (P.completionPlace.filtration 0 ⧸
        (P.completionPlace.filtration e).submoduleOf (P.completionPlace.filtration 0)) := by
  let f : P.completionPlace.integers ≃ₗ[k] P.completionPlace.filtration 0 :=
    { toFun := fun x ↦ ⟨x.1, P.completionPlace.mem_filtration_zero_iff.mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, P.completionPlace.mem_filtration_zero_iff.mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let I : Submodule k P.completionPlace.integers := (completionIdealPow P e).restrictScalars k
  let J : Submodule k (P.completionPlace.filtration 0) :=
    (P.completionPlace.filtration e).submoduleOf (P.completionPlace.filtration 0)
  have hmap : I.map (f : P.completionPlace.integers →ₗ[k] P.completionPlace.filtration 0) = J := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨x, hx, hxEq⟩
      have hzx : z = (x : P.Completion) := (congrArg Subtype.val hxEq).symm
      change z ∈ P.completionPlace.filtration e
      rw [hzx]
      exact (mem_completionIdealPow_iff_coe_mem_filtration P e x).mp hx
    · intro hzJ
      refine ⟨⟨z, P.completionPlace.mem_filtration_zero_iff.mp hz⟩, ?_, rfl⟩
      exact (mem_completionIdealPow_iff_coe_mem_filtration P e _).mpr hzJ
  exact Submodule.Quotient.equiv I J f hmap

/-- The cardinality of the quotient ring `P.completionPlace.integers ⧸ completionIdealPow P e`
equals `Nat.card k ^ (e * P.degree)`. -/
theorem natCard_quotient_completionIdealPow (hF : IsFunctionField k F)
    (P : Place k F) (e : ℕ) :
    Nat.card (P.completionPlace.integers ⧸ completionIdealPow P e) =
      Nat.card k ^ (e * P.degree) := by
  have _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  have _ : FiniteDimensional k P.completionPlace.ResidueField :=
    Module.Finite.equiv P.residueFieldEquivCompletion.toLinearEquiv
  have hdeg : P.completionPlace.degree = P.degree := by
    rw [Place.degree_eq_finrank, Place.degree_eq_finrank]
    exact P.residueFieldEquivCompletion.toLinearEquiv.finrank_eq.symm
  have _ : FiniteDimensional k
      (P.completionPlace.filtration 0 ⧸
        (P.completionPlace.filtration e).submoduleOf (P.completionPlace.filtration 0)) :=
    P.completionPlace.finiteDimensional_quotient_filtration 0 e
  have _ : FiniteDimensional k (P.completionPlace.integers ⧸ completionIdealPow P e) :=
    Module.Finite.equiv (quotientCompletionIdealPowLinearEquiv P e).symm
  rw [Module.natCard_eq_pow_finrank (K := k),
    (quotientCompletionIdealPowLinearEquiv P e).finrank_eq]
  have hrank := P.completionPlace.finrank_quotient_filtration_add 0 e
  rw [zero_add, hdeg] at hrank
  rw [hrank]

private theorem finite_quotient_completionIdealPow [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (e : ℕ) :
    Finite (P.completionPlace.integers ⧸ completionIdealPow P e) := by
  have hcard := natCard_quotient_completionIdealPow hF P e
  have hpos : 0 < Nat.card k ^ (e * P.degree) := pow_pos Nat.card_pos _
  exact Nat.finite_of_card_ne_zero (by omega)

/-- The Haar measure of `completionIdealPow P e` is `(Nat.card k ^ (e * P.degree))⁻¹`. -/
theorem placeHaarMeasure_completionIdealPow [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (e : ℕ) :
    placeHaarMeasure hF P (completionIdealPow P e : Set P.completionPlace.integers) =
      ((Nat.card k : ENNReal) ^ (e * P.degree))⁻¹ := by
  classical
  have _ := secondCountableTopology_completionIntegers hF P
  have _ := isAddHaarMeasure_placeHaarMeasure hF P
  have _ := isProbabilityMeasure_placeHaarMeasure hF P
  have hcard := natCard_quotient_completionIdealPow hF P e
  have hpos : 0 < Nat.card k ^ (e * P.degree) := pow_pos Nat.card_pos _
  have _ := finite_quotient_completionIdealPow hF P e
  let _ : Fintype (P.completionPlace.integers ⧸ completionIdealPow P e) := Fintype.ofFinite _
  let rep : (P.completionPlace.integers ⧸ completionIdealPow P e) →
      P.completionPlace.integers := Quotient.out
  let coset : (P.completionPlace.integers ⧸ completionIdealPow P e) →
      Set P.completionPlace.integers :=
    fun q ↦ (fun x ↦ rep q + x) '' (completionIdealPow P e : Set P.completionPlace.integers)
  have hdisj : Pairwise (Function.onFun Disjoint coset) := by
    intro q₁ q₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    have hsub : rep q₁ - rep q₂ ∈ completionIdealPow P e := by
      have : rep q₁ - rep q₂ = y₂ - y₁ := by
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
          (congrArg (fun t ↦ t - rep q₂ - y₁) hEq).symm
      exact this ▸ (completionIdealPow P e).sub_mem hy₂ hy₁
    exact hne (by simpa [rep] using Ideal.Quotient.eq.mpr hsub)
  have hunion : (⋃ q, coset q) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨Ideal.Quotient.mk (completionIdealPow P e) x, x - rep _, ?_, by abel_nf⟩
    exact Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _).symm
  have hmeas : ∀ q, MeasurableSet (coset q) := fun q ↦
    ((Homeomorph.addLeft (rep q)).isOpenMap _
      (isClopen_completionIdealPow P e).isOpen).measurableSet
  have hcoset_eq : ∀ q, placeHaarMeasure hF P (coset q) =
      placeHaarMeasure hF P (completionIdealPow P e : Set P.completionPlace.integers) := fun q ↦ by
    have hEq : coset q = (fun x ↦ (-rep q) + x) ⁻¹'
        (completionIdealPow P e : Set P.completionPlace.integers) := by
      ext x
      exact ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ by simpa using hy, fun hx ↦ ⟨-rep q + x, hx, by abel_nf⟩⟩
    rw [hEq, measure_preimage_add]
  have hsum : (Fintype.card (P.completionPlace.integers ⧸ completionIdealPow P e) : ENNReal) *
      placeHaarMeasure hF P (completionIdealPow P e : Set P.completionPlace.integers) = 1 := by
    calc (Fintype.card (P.completionPlace.integers ⧸ completionIdealPow P e) : ENNReal) *
          placeHaarMeasure hF P (completionIdealPow P e : Set P.completionPlace.integers)
        = ∑ q, placeHaarMeasure hF P (coset q) := by simp [hcoset_eq]
      _ = placeHaarMeasure hF P (⋃ q, coset q) := by
          rw [← measure_biUnion_finset (s := Finset.univ)
            (fun q₁ _ q₂ _ h ↦ hdisj h) (fun q _ ↦ hmeas q)]
          simp
      _ = 1 := by rw [hunion, placeHaarMeasure_univ]
  rw [← Nat.card_eq_fintype_card, hcard] at hsum
  have hne0 : ((Nat.card k : ENNReal) ^ (e * P.degree)) ≠ 0 := by exact_mod_cast hpos.ne'
  have hnetop : ((Nat.card k : ENNReal) ^ (e * P.degree)) ≠ ⊤ := by
    exact_mod_cast ENNReal.natCast_ne_top (Nat.card k ^ (e * P.degree))
  have hpow : ((Nat.card k ^ (e * P.degree) : ℕ) : ENNReal) =
      (Nat.card k : ENNReal) ^ (e * P.degree) := by push_cast; rfl
  rw [hpow] at hsum
  calc placeHaarMeasure hF P (completionIdealPow P e : Set P.completionPlace.integers)
      = ((Nat.card k : ENNReal) ^ (e * P.degree))⁻¹ *
          ((Nat.card k : ENNReal) ^ (e * P.degree) *
            placeHaarMeasure hF P (completionIdealPow P e : Set P.completionPlace.integers)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ = ((Nat.card k : ENNReal) ^ (e * P.degree))⁻¹ := by rw [hsum, mul_one]

/-- Every coset of `completionIdealPow P e` has Haar measure `(Nat.card k ^ (e * P.degree))⁻¹`. -/
theorem placeHaarMeasure_coset_completionIdealPow [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (e : ℕ) (a : P.completionPlace.integers) :
    placeHaarMeasure hF P {x | x - a ∈ completionIdealPow P e} =
      ((Nat.card k : ENNReal) ^ (e * P.degree))⁻¹ := by
  have _ := secondCountableTopology_completionIntegers hF P
  have _ := isAddHaarMeasure_placeHaarMeasure hF P
  have hEq : {x : P.completionPlace.integers | x - a ∈ completionIdealPow P e} =
      (fun x ↦ (-a) + x) ⁻¹' (completionIdealPow P e : Set P.completionPlace.integers) := by
    ext x; simp [sub_eq_add_neg, add_comm]
  rw [hEq, measure_preimage_add, placeHaarMeasure_completionIdealPow]

/-- Every product coset of `completionIdealPow P e` in `Fin d → P.completionPlace.integers` has
product Haar measure `(Nat.card k ^ (e * P.degree * d))⁻¹`. -/
theorem placeProductHaarMeasure_coset_completionIdealPow [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (d e : ℕ) (a : Fin d → P.completionPlace.integers) :
    placeProductHaarMeasure hF P d {x | ∀ i, x i - a i ∈ completionIdealPow P e} =
      ((Nat.card k : ENNReal) ^ (e * P.degree * d))⁻¹ := by
  have _ := isProbabilityMeasure_placeHaarMeasure hF P
  have hEq :
      {x : Fin d → P.completionPlace.integers | ∀ i, x i - a i ∈ completionIdealPow P e} =
      Set.univ.pi
        (fun i ↦ {y : P.completionPlace.integers | y - a i ∈ completionIdealPow P e}) := by
    ext x; simp
  rw [hEq, placeProductHaarMeasure_def, Measure.pi_pi]
  simp only [placeHaarMeasure_coset_completionIdealPow, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.inv_pow, ← pow_mul]

/-- Any continuous additive automorphism of `Fin d → P.completionPlace.integers` preserves
`placeProductHaarMeasure hF P d`. -/
theorem placeProductHaarMeasure_map_continuousAddEquiv [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (d : ℕ)
    (φ : (Fin d → P.completionPlace.integers) ≃+ (Fin d → P.completionPlace.integers))
    (hφ : Continuous φ) (hφ_symm : Continuous φ.symm) :
    (placeProductHaarMeasure hF P d).map φ = placeProductHaarMeasure hF P d := by
  have _ := compactSpace_completionIntegers hF P
  have _ := secondCountableTopology_completionIntegers hF P
  have _ := isProbabilityMeasure_placeProductHaarMeasure hF P d
  have _ := isAddHaarMeasure_placeProductHaarMeasure hF P d
  have _ : ((placeProductHaarMeasure hF P d).map φ).IsAddHaarMeasure :=
    φ.isAddHaarMeasure_map (placeProductHaarMeasure hF P d) hφ hφ_symm
  have _ : IsProbabilityMeasure ((placeProductHaarMeasure hF P d).map φ) :=
    ⟨by rw [Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ,
      placeProductHaarMeasure_univ]⟩
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- A continuous additive automorphism of `Fin d → P.completionPlace.integers` preserves the
product Haar measure of every subset. -/
theorem placeProductHaarMeasure_image_continuousAddEquiv [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (d : ℕ)
    (φ : (Fin d → P.completionPlace.integers) ≃+ (Fin d → P.completionPlace.integers))
    (hφ : Continuous φ) (hφ_symm : Continuous φ.symm)
    (U : Set (Fin d → P.completionPlace.integers)) :
    placeProductHaarMeasure hF P d (φ '' U) = placeProductHaarMeasure hF P d U := by
  have _ := secondCountableTopology_completionIntegers hF P
  let hme : (Fin d → P.completionPlace.integers) ≃ᵐ (Fin d → P.completionPlace.integers) :=
    { toEquiv := φ.symm.toEquiv
      measurable_toFun := hφ_symm.measurable
      measurable_invFun := hφ.measurable }
  have hmap := placeProductHaarMeasure_map_continuousAddEquiv hF P d φ.symm hφ_symm hφ
  have himg : φ '' U = hme ⁻¹' U := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, hme]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ by simpa [← hxy] using hy,
      fun hx ↦ ⟨φ.symm x, hx, φ.apply_symm_apply x⟩⟩
  rw [himg, ← hme.map_apply U]
  exact congrArg (fun μ : Measure _ ↦ μ U) hmap

/-- A subset `C` of `Fin d → P.completionPlace.integers` is a cylinder at level `e` if membership
in `C` depends only on the coordinates modulo `completionIdealPow P e`. -/
def IsCylinderAtLevel (P : Place k F) (d e : ℕ)
    (C : Set (Fin d → P.completionPlace.integers)) : Prop :=
  ∀ x y, (∀ i, x i - y i ∈ completionIdealPow P e) → (x ∈ C ↔ y ∈ C)

/-- Unfolding lemma for `IsCylinderAtLevel`. -/
theorem isCylinderAtLevel_def (P : Place k F) (d e : ℕ)
    (C : Set (Fin d → P.completionPlace.integers)) :
    IsCylinderAtLevel P d e C ↔
      ∀ x y, (∀ i, x i - y i ∈ completionIdealPow P e) → (x ∈ C ↔ y ∈ C) :=
  Iff.rfl

/-- Every level-`e` cylinder in `Fin d → P.completionPlace.integers` is clopen. -/
theorem isClopen_of_isCylinderAtLevel (P : Place k F) (d e : ℕ)
    {C : Set (Fin d → P.completionPlace.integers)} (hC : IsCylinderAtLevel P d e C) :
    IsClopen C := by
  have hopen : ∀ S : Set (Fin d → P.completionPlace.integers), IsCylinderAtLevel P d e S →
      IsOpen S := fun S hS ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ by
    refine ⟨{y | ∀ i, y i - x i ∈ completionIdealPow P e}, fun y hy ↦ (hS y x hy).mpr hx, ?_,
      fun i ↦ by simp⟩
    rw [show {y : Fin d → P.completionPlace.integers | ∀ i, y i - x i ∈ completionIdealPow P e} =
        Set.univ.pi (fun i ↦ (fun z ↦ z - x i) ⁻¹'
          (completionIdealPow P e : Set P.completionPlace.integers)) by ext; simp]
    exact isOpen_set_pi Set.finite_univ fun i _ ↦
      ((isClopen_completionIdealPow P e).isOpen).preimage (continuous_id.sub continuous_const)
  exact ⟨by simpa only [compl_compl] using
      (hopen Cᶜ fun x y hxy ↦ not_congr (hC x y hxy)).isClosed_compl,
    hopen C hC⟩

/-- Neighborhood basis of `0` in `Fin d → P.completionPlace.integers` given by product cosets of
`completionIdealPow P e`. -/
private theorem exists_level_coset_subset_of_isOpen (P : Place k F) (d : ℕ)
    {W : Set (Fin d → P.completionPlace.integers)} (hW : IsOpen W)
    {x : Fin d → P.completionPlace.integers} (hx : x ∈ W) :
    ∃ e : ℕ, {y | ∀ i, y i - x i ∈ completionIdealPow P e} ⊆ W := by
  obtain ⟨U, hUopen, hUW⟩ := isOpen_pi_iff'.mp hW x hx
  have hcoord : ∀ i : Fin d, ∃ e : ℕ,
      {z : P.completionPlace.integers | z - x i ∈ completionIdealPow P e} ⊆ U i := fun i ↦ by
    obtain ⟨V, hV, hVU⟩ := nhds_induced Subtype.val (x i) ▸ (hUopen i).1.mem_nhds (hUopen i).2
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hV
    obtain ⟨e, he⟩ := WithZero.exists_exp_neg_natCast_lt
      (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
    refine ⟨e, fun z hz ↦ hVU (hγ ?_)⟩
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact ((mem_completionIdealPow_iff_valuation_le P e (z - x i)).mp hz).trans_lt he
  choose e he using hcoord
  refine ⟨Finset.univ.sup e, fun y hy ↦ hUW fun i _ ↦ he i ?_⟩
  exact Ideal.pow_le_pow_right (Finset.le_sup (f := e) (Finset.mem_univ i)) (hy i)

/-- Every subset `U` whose boundary has zero Haar measure can be sandwiched between
level-`e` clopen cylinders `C ⊆ U ⊆ D` with `μ(D) - μ(C) < ε`. -/
theorem exists_isCylinderAtLevel_sandwich [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (d : ℕ) {U : Set (Fin d → P.completionPlace.integers)}
    (hU_bd : placeProductHaarMeasure hF P d (frontier U) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ) (C D : Set (Fin d → P.completionPlace.integers)),
      IsCylinderAtLevel P d e C ∧ IsCylinderAtLevel P d e D ∧
      C ⊆ U ∧ U ⊆ D ∧
      (placeProductHaarMeasure hF P d D).toReal -
        (placeProductHaarMeasure hF P d C).toReal < ε := by
  classical
  have _ := compactSpace_completionIntegers hF P
  have _ := secondCountableTopology_completionIntegers hF P
  have _ := isProbabilityMeasure_placeProductHaarMeasure hF P d
  have _ := isAddHaarMeasure_placeProductHaarMeasure hF P d
  let μ := placeProductHaarMeasure hF P d
  let ball (e : ℕ) (x : Fin d → P.completionPlace.integers) :
      Set (Fin d → P.completionPlace.integers) :=
    {y | ∀ i, y i - x i ∈ completionIdealPow P e}
  let D (e : ℕ) : Set (Fin d → P.completionPlace.integers) := {y | ∃ x ∈ closure U, y ∈ ball e x}
  let C (e : ℕ) : Set (Fin d → P.completionPlace.integers) := {y | ball e y ⊆ interior U}
  have hCylD : ∀ e, IsCylinderAtLevel P d e (D e) := fun e y₁ y₂ h12 ↦ by
    constructor <;> rintro ⟨x, hx, hball⟩ <;> refine ⟨x, hx, fun i ↦ ?_⟩
    · exact show y₂ i - x i = (y₁ i - x i) - (y₁ i - y₂ i) by ring ▸
        (completionIdealPow P e).sub_mem (hball i) (h12 i)
    · exact show y₁ i - x i = (y₂ i - x i) + (y₁ i - y₂ i) by ring ▸
        (completionIdealPow P e).add_mem (hball i) (h12 i)
  have hCylC : ∀ e, IsCylinderAtLevel P d e (C e) := fun e y₁ y₂ h12 ↦ by
    have hballEq : ball e y₁ = ball e y₂ := by
      ext z; constructor <;> intro hz i
      · exact show z i - y₂ i = (z i - y₁ i) + (y₁ i - y₂ i) by ring ▸
          (completionIdealPow P e).add_mem (hz i) (h12 i)
      · exact show z i - y₁ i = (z i - y₂ i) - (y₁ i - y₂ i) by ring ▸
          (completionIdealPow P e).sub_mem (hz i) (h12 i)
    simp only [C, Set.mem_ofPred_eq, hballEq]
  have hD_anti : Antitone D := fun _ _ h12 _ ⟨x, hx, hyx⟩ ↦
    ⟨x, hx, fun i ↦ Ideal.pow_le_pow_right h12 (hyx i)⟩
  have hC_mono : Monotone C := fun _ _ h12 _ hy _ hz ↦
    hy fun i ↦ Ideal.pow_le_pow_right h12 (hz i)
  have hD_iInter : (⋂ e, D e) = closure U := subset_antisymm
    (fun y hy ↦ by
      by_contra hy_not
      obtain ⟨e, he⟩ := exists_level_coset_subset_of_isOpen P d isClosed_closure.isOpen_compl hy_not
      obtain ⟨x, hx, hyx⟩ := Set.mem_iInter.mp hy e
      exact he (fun i ↦ show x i - y i = -(y i - x i) by ring ▸
        (completionIdealPow P e).neg_mem (hyx i)) hx)
    (Set.subset_iInter fun _ x hx ↦ ⟨x, hx, fun _ ↦ by simp⟩)
  have hC_iUnion : (⋃ e, C e) = interior U := subset_antisymm
    (Set.iUnion_subset fun _ _ hy ↦ hy fun _ ↦ by simp)
    (fun _ hy ↦ let ⟨e, he⟩ := exists_level_coset_subset_of_isOpen P d isOpen_interior hy
      Set.mem_iUnion.mpr ⟨e, he⟩)
  have hD_meas : ∀ e, MeasurableSet (D e) :=
    fun e ↦ (isClopen_of_isCylinderAtLevel P d e (hCylD e)).isOpen.measurableSet
  have hD_tendsto : Filter.Tendsto (fun e ↦ μ (D e)) Filter.atTop (𝓝 (μ (closure U))) :=
    hD_iInter ▸ MeasureTheory.tendsto_measure_iInter_atTop
      (fun e ↦ (hD_meas e).nullMeasurableSet) hD_anti ⟨0, measure_ne_top μ (D 0)⟩
  have hC_tendsto : Filter.Tendsto (fun e ↦ μ (C e)) Filter.atTop (𝓝 (μ (interior U))) :=
    hC_iUnion ▸ MeasureTheory.tendsto_measure_iUnion_atTop hC_mono
  have hcl_eq : μ (closure U) = μ (interior U) := by
    have hdisj : Disjoint (interior U) (frontier U) :=
      Set.disjoint_left.mpr fun _ hx hfx ↦ hfx.2 hx
    rw [show closure U = interior U ∪ frontier U from
      by rw [frontier, union_sdiff_cancel interior_subset_closure],
      measure_union hdisj isClosed_frontier.measurableSet, hU_bd, add_zero]
  have hD_real : Filter.Tendsto (fun e ↦ (μ (D e)).toReal) Filter.atTop
      (𝓝 (μ (interior U)).toReal) :=
    hcl_eq ▸ (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hD_tendsto
  have hC_real : Filter.Tendsto (fun e ↦ (μ (C e)).toReal) Filter.atTop
      (𝓝 (μ (interior U)).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hC_tendsto
  have hdiff : Filter.Tendsto (fun e ↦ (μ (D e)).toReal - (μ (C e)).toReal)
      Filter.atTop (𝓝 0) := by simpa only [sub_self] using hD_real.sub hC_real
  obtain ⟨e, he⟩ := (hdiff.eventually (Iio_mem_nhds hε)).exists
  exact ⟨e, C e, D e, hCylC e, hCylD e, fun _ hy ↦ interior_subset (hy fun _ ↦ by simp),
    fun _ hx ↦ ⟨_, subset_closure hx, fun _ ↦ by simp⟩, he⟩

end LocalHaar

/-! ### Part 2: Holomorphy ring Dedekind structure, embeddings, and residue fields -/

section HolomorphyRing

/-- For any proper subset `S` of places of an algebraic function field `F / k`, the holomorphy
ring `holomorphyRing S` is a Dedekind domain. -/
theorem isDedekindDomain_holomorphyRing (hF : IsFunctionField k F) {S : Set (Place k F)}
    (hS_ne_univ : S ≠ Set.univ) : IsDedekindDomain ↥(holomorphyRing S) := by
  obtain ⟨Q, hQ⟩ := (Set.ne_univ_iff_exists_notMem S).mp hS_ne_univ
  have hQ_fin : ({Q} : Set (Place k F)).Finite := Set.finite_singleton Q
  let R := ↥(holomorphyRing ({Q} : Set (Place k F))ᶜ)
  have _ : IsDedekindDomain R := isDedekindDomain_holomorphyRing_compl hF hQ_fin
  have _ : IsFractionRing R F :=
    isFractionRing_holomorphyRing hF ⟨Q, by simp⟩
  have _ : IsScalarTower k R F := .of_algebraMap_eq fun _ ↦ rfl
  have hS_fin : ∀ P ∈ S, ∀ r : R, algebraMap R F r ∈ P.integers := by
    intro P hPS r
    have hPQ : P ≠ Q := fun h ↦ hQ (h ▸ hPS)
    exact mem_holomorphyRing_iff.mp r.2 P hPQ
  let T : Set (IsDedekindDomain.HeightOneSpectrum R) :=
    (Place.ofPrime (R := R) k F ⁻¹' S)ᶜ
  have hEq : holomorphyRing S = (T.integer F).restrictScalars k :=
    holomorphyRing_eq_restrictScalars_integer hS_fin
  let e : ↥(holomorphyRing S) ≃+* ↥(T.integer F) :=
    (Subalgebra.equivOfEq _ _ hEq).toRingEquiv
  have _ := isNoetherianRing_of_ringEquiv ↥(T.integer F) e.symm
  have _ := Ring.DimensionLEOne.of_ringEquiv e
  have _ := isFractionRing_holomorphyRing hF ⟨Q, hQ⟩
  exact (isDedekindDomain_iff ↥(holomorphyRing S) F).mpr
    ⟨inferInstance, inferInstance, inferInstance, fun {x} hx ↦ by
      have hx' : x ∈ holomorphyRing S := Subring.isIntegrallyClosedIn_iff.mp
        (inferInstanceAs (IsIntegrallyClosedIn ↥(holomorphyRing S) F)) hx
      exact ⟨⟨x, hx'⟩, rfl⟩⟩

/-- Canonical `k`-algebra embedding of `holomorphyRing S` into the completed ring of integers
`P.completionPlace.integers` at any `P ∈ S`. -/
noncomputable def holomorphyToCompletionIntegers {S : Set (Place k F)} {P : Place k F}
    (hP : P ∈ S) : ↥(holomorphyRing S) →ₐ[k] P.completionPlace.integers where
  toFun x := P.completionIntegersEmbedding ⟨(x : F), coe_holomorphyRing_subset_integers hP x.2⟩
  map_one' := Subtype.ext <| by
    simpa only [OneMemClass.coe_one, Place.completionIntegersEmbedding_apply] using
      map_one P.completionEmbedding
  map_mul' x y := Subtype.ext <| by
    simpa only [MulMemClass.coe_mul, Place.completionIntegersEmbedding_apply] using
      map_mul P.completionEmbedding (x : F) (y : F)
  map_zero' := Subtype.ext <| by
    simpa only [ZeroMemClass.coe_zero, Place.completionIntegersEmbedding_apply] using
      map_zero P.completionEmbedding
  map_add' x y := Subtype.ext <| by
    simpa only [AddMemClass.coe_add, Place.completionIntegersEmbedding_apply] using
      map_add P.completionEmbedding (x : F) (y : F)
  commutes' c := by
    apply Subtype.ext
    rw [Place.completionIntegersEmbedding_apply]
    change P.completionEmbedding ((algebraMap k (holomorphyRing S) c : F)) =
      ((algebraMap k P.completionPlace.integers c : P.completionPlace.integers) : P.Completion)
    rw [Subalgebra.coe_algebraMap, P.completionPlace.coe_algebraMap_constants,
      P.completionEmbedding.commutes]

@[simp]
theorem coe_holomorphyToCompletionIntegers {S : Set (Place k F)} {P : Place k F}
    (hP : P ∈ S) (x : ↥(holomorphyRing S)) :
    (holomorphyToCompletionIntegers hP x : P.Completion) = P.completionEmbedding (x : F) := by
  exact P.completionIntegersEmbedding_apply ⟨(x : F), coe_holomorphyRing_subset_integers hP x.2⟩

/-- Evaluation formula for `holomorphyToCompletionIntegers`. -/
theorem holomorphyToCompletionIntegers_apply {S : Set (Place k F)} {P : Place k F}
    (hP : P ∈ S) (x : ↥(holomorphyRing S)) :
    holomorphyToCompletionIntegers hP x =
      P.completionIntegersEmbedding ⟨(x : F), coe_holomorphyRing_subset_integers hP x.2⟩ := by
  rfl

/-- Tuple version of `holomorphyToCompletionIntegers`. -/
noncomputable def holomorphyToCompletionIntegersTuple {S : Set (Place k F)} {P : Place k F}
    (hP : P ∈ S) (d : ℕ) :
    (Fin d → ↥(holomorphyRing S)) → (Fin d → P.completionPlace.integers) :=
  fun x i ↦ holomorphyToCompletionIntegers hP (x i)

@[simp]
theorem holomorphyToCompletionIntegersTuple_apply {S : Set (Place k F)} {P : Place k F}
    (hP : P ∈ S) (d : ℕ) (x : Fin d → ↥(holomorphyRing S)) (i : Fin d) :
    holomorphyToCompletionIntegersTuple hP d x i = holomorphyToCompletionIntegers hP (x i) := by
  rfl

/-- Evaluation of `holomorphyRing S` at `P ∈ S`, landing in `P.ResidueField`. -/
noncomputable def holomorphyToResidueField {S : Set (Place k F)} {P : Place k F}
    (hP : P ∈ S) : ↥(holomorphyRing S) →ₐ[k] P.ResidueField :=
  P.residueHom fun r ↦ coe_holomorphyRing_subset_integers hP r.2

@[simp]
theorem holomorphyToResidueField_apply {S : Set (Place k F)} {P : Place k F}
    (hP : P ∈ S) (x : ↥(holomorphyRing S)) :
    holomorphyToResidueField hP x =
      IsLocalRing.residue P.integers ⟨(x : F), coe_holomorphyRing_subset_integers hP x.2⟩ := by
  exact P.residueHom_apply (fun r ↦ coe_holomorphyRing_subset_integers hP r.2) x

/-- The prime center ideal of a place `P ∈ S` in `holomorphyRing S`, consisting of elements with
positive order at `P`. -/
noncomputable def holomorphyCenterIdeal {S : Set (Place k F)} {P : Place k F}
    (hP : P ∈ S) : Ideal ↥(holomorphyRing S) :=
  RingHom.ker (holomorphyToResidueField hP : ↥(holomorphyRing S) →+* P.ResidueField)

/-- Unfolding lemma for `holomorphyCenterIdeal`. -/
theorem holomorphyCenterIdeal_def {S : Set (Place k F)} {P : Place k F} (hP : P ∈ S) :
    holomorphyCenterIdeal hP =
      RingHom.ker (holomorphyToResidueField hP : ↥(holomorphyRing S) →+* P.ResidueField) := by
  rfl

@[simp]
theorem mem_holomorphyCenterIdeal_iff {S : Set (Place k F)} {P : Place k F} (hP : P ∈ S)
    (x : ↥(holomorphyRing S)) :
    x ∈ holomorphyCenterIdeal hP ↔ P.valuation (x : F) < 1 := by
  rw [holomorphyCenterIdeal_def, RingHom.mem_ker, RingHom.coe_coe,
    holomorphyToResidueField_apply, P.residue_eq_zero_iff_valuation_lt_one]

/-- The residue map `holomorphyToResidueField hP` is surjective whenever `S ≠ Set.univ`. -/
theorem holomorphyToResidueField_surjective (hF : IsFunctionField k F) {S : Set (Place k F)}
    (hS_ne_univ : S ≠ Set.univ) {P : Place k F} (hP : P ∈ S) :
    Function.Surjective (holomorphyToResidueField hP) := by
  let _ : IsDedekindDomain ↥(holomorphyRing S) :=
    isDedekindDomain_holomorphyRing hF hS_ne_univ
  let _ : IsFractionRing ↥(holomorphyRing S) F :=
    isFractionRing_holomorphyRing hF ((Set.ne_univ_iff_exists_notMem S).mp hS_ne_univ)
  have hS : ∀ r : ↥(holomorphyRing S), algebraMap ↥(holomorphyRing S) F r ∈ P.integers :=
    fun r ↦ coe_holomorphyRing_subset_integers hP r.2
  have hsurj := P.residueRingHom_surjective hS
  intro y
  obtain ⟨r, hr⟩ := hsurj y
  refine ⟨r, ?_⟩
  simpa [holomorphyToResidueField_apply] using hr

/-- Canonical `k`-algebra isomorphism between `holomorphyRing S ⧸ holomorphyCenterIdeal hP`
and `P.ResidueField` when `S ≠ Set.univ`. -/
noncomputable def holomorphyQuotientEquivResidueField (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) {P : Place k F} (hP : P ∈ S) :
    (↥(holomorphyRing S) ⧸ holomorphyCenterIdeal hP) ≃ₐ[k] P.ResidueField :=
  let φ : ↥(holomorphyRing S) →+* P.ResidueField :=
    (holomorphyToResidueField hP : ↥(holomorphyRing S) →+* P.ResidueField)
  let hsurj : Function.Surjective φ := holomorphyToResidueField_surjective hF hS_ne_univ hP
  AlgEquiv.ofRingEquiv
    (f := (Ideal.quotEquivOfEq (holomorphyCenterIdeal_def hP)).trans
      (RingHom.quotientKerEquivOfSurjective hsurj))
    fun c ↦ by
      rw [← Ideal.Quotient.mk_comp_algebraMap, RingHom.comp_apply, RingEquiv.trans_apply,
        Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
      exact (holomorphyToResidueField hP).commutes c

@[simp]
theorem holomorphyQuotientEquivResidueField_mk (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) {P : Place k F} (hP : P ∈ S)
    (x : ↥(holomorphyRing S)) :
    holomorphyQuotientEquivResidueField hF hS_ne_univ hP
        (Ideal.Quotient.mk (holomorphyCenterIdeal hP) x) =
      holomorphyToResidueField hP x := by
  simp only [holomorphyQuotientEquivResidueField, AlgEquiv.ofRingEquiv_apply,
    RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact RingHom.quotientKerEquivOfSurjective_apply_mk
    (holomorphyToResidueField_surjective hF hS_ne_univ hP) x

end HolomorphyRing

/-! ### Part 3: High-degree Riemann–Roch, congruence fiber counting, and zeta convergence -/

section RiemannRochCongruence

/-- The cardinality of `riemannRochSpace D` equals `Nat.card k ^ Divisor.dim D`. -/
theorem natCard_riemannRochSpace (hF : IsFunctionField k F) (D : Divisor k F) :
    Nat.card (riemannRochSpace D) = Nat.card k ^ Divisor.dim D := by
  have _ := finiteDimensional_riemannRochSpace hF D
  rw [Divisor.dim_def]
  exact Module.natCard_eq_pow_finrank

/-- General upper bound on Riemann–Roch dimension without assuming `IsIntegrallyClosedIn k F`:
`Divisor.dim A ≤ max 0 (Divisor.degree A + Module.finrank k (algebraicClosure k F))`. -/
theorem dim_le_max_zero_degree_add_finrank (hF : IsFunctionField k F) (A : Divisor k F) :
    (Divisor.dim A : ℤ) ≤ max 0 (Divisor.degree A + Module.finrank k (algebraicClosure k F)) := by
  by_cases hbot : riemannRochSpace A = ⊥
  · rw [(Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF A).mpr hbot, Nat.cast_zero]
    exact le_max_left _ _
  · exact (Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot hF hbot).trans
      (le_max_right _ _)

/-- High-degree Riemann–Roch without assuming `IsIntegrallyClosedIn k F`:
there exist constants `C, C₀ : ℤ` such that `Divisor.dim D = Divisor.degree D + C₀` whenever
`C ≤ Divisor.degree D`. -/
theorem exists_deg_bound_riemannRoch (hF : IsFunctionField k F) :
    ∃ C C₀ : ℤ, ∀ D : Divisor k F, C ≤ Divisor.degree D →
      (Divisor.dim D : ℤ) = Divisor.degree D + C₀ := by
  let k' := algebraicClosure k F
  have _ : FiniteDimensional k k' := hF.finiteDimensional_algebraicClosure
  have hFk' : IsFunctionField k' F := hF.algebraicClosure
  have hex' : IsIntegrallyClosedIn k' F := isIntegrallyClosedIn_algebraicClosure
  have hdeg_pos : 0 < Module.finrank k k' := Module.finrank_pos
  let d₀ : ℤ := Module.finrank k k'
  let g' : ℤ := genus k' F
  let C' : ℤ := 2 * g' - 1
  let ePlace : Place k F ≃ Place k' F := Place.constantsEquiv k k' F
  let mapDiv : Divisor k F →+ Divisor k' F := Finsupp.mapDomain.addMonoidHom ePlace
  have hcoeff : ∀ (D : Divisor k F) (P : Place k F),
      (mapDiv D).coeff (ePlace P) = D.coeff P := fun D P ↦
    Finsupp.mapDomain_apply_of_injective ePlace.injective D P
  have hdeg_place : ∀ P : Place k F,
      (P.degree : ℤ) = d₀ * ((ePlace P).degree : ℤ) := fun P ↦ by
    let _ : Algebra k' P.integers := ((k'.val.toRingHom.codRestrict P.integers
      fun x ↦ P.mem_integers_of_mem_algebraicClosure x.2)).toAlgebra
    have _ : IsScalarTower k k' P.integers := .of_algebraMap_eq fun _ ↦ Subtype.ext rfl
    let eRes : (ePlace P).ResidueField ≃+* P.ResidueField :=
      IsLocalRing.ResidueField.mapEquiv (RingEquiv.subringCongr
        (congrArg ValuationSubring.toSubring (Place.integers_constantsEquiv P)))
    let _ : Algebra k' P.ResidueField :=
      (eRes.toRingHom.comp (algebraMap k' (ePlace P).ResidueField)).toAlgebra
    have _ : IsScalarTower k k' P.ResidueField := .of_algebraMap_eq fun c ↦ by
      change algebraMap k P.ResidueField c =
        eRes (algebraMap k' (ePlace P).ResidueField (algebraMap k k' c))
      rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
        IsScalarTower.algebraMap_apply k' (ePlace P).integers (ePlace P).ResidueField,
        IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue P.integers) (Subtype.ext rfl)
    have heRes_alg : (ePlace P).ResidueField ≃ₐ[k'] P.ResidueField :=
      AlgEquiv.ofRingEquiv (f := eRes) fun _ ↦ rfl
    rw [Place.degree_eq_finrank, Place.degree_eq_finrank,
      ← Module.finrank_mul_finrank k k' P.ResidueField, heRes_alg.toLinearEquiv.finrank_eq]
    push_cast [d₀]; rfl
  have hdeg_div : ∀ D : Divisor k F, Divisor.degree D = d₀ * Divisor.degree (mapDiv D) := fun D ↦ by
    rw [Divisor.degree_apply, Divisor.degree_apply]
    change (D.sum fun P n ↦ n * (P.degree : ℤ)) =
      d₀ * (Finsupp.mapDomain ePlace D).sum fun P' n ↦ (AddMonoidHom.mulRight (P'.degree : ℤ)) n
    rw [Finsupp.sum_mapDomain_index_addMonoidHom]
    simp only [AddMonoidHom.mulRight_apply, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P _ ↦ by rw [hdeg_place P]; ring
  have hdim_div : ∀ D : Divisor k F,
      (Divisor.dim D : ℤ) = d₀ * ((Divisor.dim (mapDiv D) : ℕ) : ℤ) := fun D ↦ by
    let V : Submodule k' F := riemannRochSpace (mapDiv D)
    have hsub : V.restrictScalars k = riemannRochSpace D := by
      ext f; change f ∈ V ↔ f ∈ riemannRochSpace D; simp only [V, mem_riemannRochSpace_iff]
      refine ⟨fun hf P ↦ ?_, fun hf Q ↦ ?_⟩
      · have hv : (ePlace P).valuation f = P.valuation f :=
          congrFun (congrArg (fun v : Valuation F ℤᵐ⁰ ↦ ⇑v) (Place.valuation_constantsEquiv P)) f
        simpa only [hv, hcoeff D P] using hf (ePlace P)
      · obtain ⟨P, rfl⟩ := ePlace.surjective Q
        have hv : (ePlace P).valuation f = P.valuation f :=
          congrFun (congrArg (fun v : Valuation F ℤᵐ⁰ ↦ ⇑v) (Place.valuation_constantsEquiv P)) f
        simpa only [hv, hcoeff D P] using hf P
    have _ : FiniteDimensional k' V := finiteDimensional_riemannRochSpace hFk' (mapDiv D)
    have _ : Module.Free k' ↥V := Module.Free.of_divisionRing k' ↥V
    have hfin := (Module.finrank_mul_finrank k k' V).symm
    rw [show Module.finrank k ↥V = Module.finrank k ↥(V.restrictScalars k) from rfl,
      hsub, ← Divisor.dim_def, ← Divisor.dim_def] at hfin
    dsimp only [d₀]; exact_mod_cast hfin
  refine ⟨d₀ * C', d₀ * (1 - g'), fun D hD ↦ ?_⟩
  have hD' : C' ≤ Divisor.degree (mapDiv D) := by
    rw [hdeg_div D] at hD
    have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; exact_mod_cast hdeg_pos
    nlinarith [hd₀_pos]
  rw [hdim_div D, hdeg_div D,
    Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hFk' hex' hD']
  ring

/-- High-degree difference formula for Riemann–Roch dimensions without assuming
`IsIntegrallyClosedIn k F`. -/
theorem exists_deg_bound_dim_sub (hF : IsFunctionField k F) :
    ∃ C : ℤ, ∀ D E : Divisor k F,
      C ≤ Divisor.degree (D - E) → C ≤ Divisor.degree D →
      (Divisor.dim (D - E) : ℤ) = (Divisor.dim D : ℤ) - Divisor.degree E := by
  obtain ⟨C, C₀, hRR⟩ := exists_deg_bound_riemannRoch hF
  refine ⟨C, fun D E hDE hD ↦ ?_⟩
  have h1 := hRR (D - E) hDE; have h2 := hRR D hD
  rw [Divisor.degree_sub] at h1; omega

/-- Auxiliary: an element of `riemannRochSpace D` is regular at every place `P`
outside `D.support`. -/
theorem mem_integers_of_mem_riemannRochSpace {D : Divisor k F}
    {P : Place k F} (hPD : P ∉ D.support) {f : F} (hf : f ∈ riemannRochSpace D) :
    f ∈ P.integers := by
  have hcoeff : D.coeff P = 0 := by
    simpa only [AlgebraicGeometry.WeilDivisor.mem_support_iff, not_not] using hPD
  rw [Place.mem_integers_iff, ← WithZero.exp_zero, ← hcoeff]
  exact mem_riemannRochSpace_iff.mp hf P

/-- The `k`-linear reduction map from `riemannRochSpace D` to the product of local congruence
quotients `Π P : T, (P.completionPlace.integers ⧸ completionIdealPow P.1 (e P.1))`, for any
divisor `D` whose support is disjoint from `S` and `T ⊆ S`. -/
noncomputable def riemannRochReduction {S : Set (Place k F)} {D : Divisor k F}
    (hDS : (D.support : Set (Place k F)) ⊆ Sᶜ)
    (T : Finset (Place k F)) (hTS : (T : Set (Place k F)) ⊆ S) (e : Place k F → ℕ) :
    riemannRochSpace D →ₗ[k]
      ∀ P : T, (P.1.completionPlace.integers ⧸ completionIdealPow P.1 (e P.1)) where
  toFun f P := Ideal.Quotient.mk (completionIdealPow P.1 (e P.1))
    (P.1.completionIntegersEmbedding
      ⟨(f : F), mem_integers_of_mem_riemannRochSpace (fun h ↦ hDS h (hTS P.2)) f.2⟩)
  map_add' f g := by
    ext P
    change Ideal.Quotient.mk (completionIdealPow P.1 (e P.1))
        (P.1.completionIntegersEmbedding ⟨(f : F) + (g : F), _⟩) =
      Ideal.Quotient.mk (completionIdealPow P.1 (e P.1))
        (P.1.completionIntegersEmbedding ⟨(f : F), _⟩) +
      Ideal.Quotient.mk (completionIdealPow P.1 (e P.1))
        (P.1.completionIntegersEmbedding ⟨(g : F), _⟩)
    rw [← map_add, ← map_add]; congr 1
  map_smul' c f := by
    ext P
    change Ideal.Quotient.mk (completionIdealPow P.1 (e P.1))
        (P.1.completionIntegersEmbedding ⟨c • (f : F), _⟩) =
      c • Ideal.Quotient.mk (completionIdealPow P.1 (e P.1))
        (P.1.completionIntegersEmbedding ⟨(f : F), _⟩)
    have hsmul : (⟨c • (f : F),
        mem_integers_of_mem_riemannRochSpace (fun h ↦ hDS h (hTS P.2))
          (Submodule.smul_mem _ c f.2)⟩ : P.1.integers) =
      c • ⟨(f : F), mem_integers_of_mem_riemannRochSpace (fun h ↦ hDS h (hTS P.2)) f.2⟩ :=
      Subtype.ext (by simp [Algebra.smul_def])
    rw [hsmul, map_smul]; rfl

@[simp]
theorem riemannRochReduction_apply {S : Set (Place k F)} {D : Divisor k F}
    (hDS : (D.support : Set (Place k F)) ⊆ Sᶜ)
    (T : Finset (Place k F)) (hTS : (T : Set (Place k F)) ⊆ S) (e : Place k F → ℕ)
    (f : riemannRochSpace D) (P : T) :
    riemannRochReduction hDS T hTS e f P =
      Ideal.Quotient.mk (completionIdealPow P.1 (e P.1))
        (P.1.completionIntegersEmbedding
          ⟨(f : F), mem_integers_of_mem_riemannRochSpace (fun h ↦ hDS h (hTS P.2)) f.2⟩) := by
  rfl

/-- The kernel of `riemannRochReduction` consists exactly of the sections in `riemannRochSpace D`
lying in `riemannRochSpace (D - ∑ P ∈ T, (e P : ℤ) • WeilDivisor.ofPoint P)`. -/
theorem ker_riemannRochReduction {S : Set (Place k F)} {D : Divisor k F}
    (hDS : (D.support : Set (Place k F)) ⊆ Sᶜ)
    (T : Finset (Place k F)) (hTS : (T : Set (Place k F)) ⊆ S) (e : Place k F → ℕ)
    (f : riemannRochSpace D) :
    f ∈ LinearMap.ker (riemannRochReduction hDS T hTS e) ↔
      (f : F) ∈ riemannRochSpace
        (D - ∑ P ∈ T, (e P : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P) := by
  classical
  rw [LinearMap.mem_ker, funext_iff]
  simp only [Pi.zero_apply, riemannRochReduction_apply, Ideal.Quotient.eq_zero_iff_mem,
    mem_completionIdealPow_iff_valuation_le, Place.completionIntegersEmbedding_apply,
    Place.valuation_completionEmbedding]
  have hsum_coeff : ∀ Q : Place k F,
      (∑ P ∈ T, (e P : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P).coeff Q =
        if Q ∈ T then (e Q : ℤ) else 0 := by
    intro Q
    change (∑ P ∈ T, (e P : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P) Q = _
    rw [Finset.sum_apply']
    have hterm : ∀ P ∈ T, ((e P : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P) Q =
        if P = Q then (e P : ℤ) else 0 := fun P _ ↦ by
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne P Q with rfl | hPQ
      · simp only [↓reduceIte]
        change (e P : ℤ) * (AlgebraicGeometry.WeilDivisor.ofPoint P).coeff P = (e P : ℤ)
        rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one]
      · simp only [hPQ, ↓reduceIte]
        change (e P : ℤ) * (AlgebraicGeometry.WeilDivisor.ofPoint P).coeff Q = 0
        rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hPQ.symm, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  rw [mem_riemannRochSpace_iff]
  constructor
  · intro hf Q
    rw [AlgebraicGeometry.WeilDivisor.coeff_sub, hsum_coeff Q]
    by_cases hQT : Q ∈ T
    · have hQnotD : Q ∉ D.support := fun h ↦ hDS h (hTS hQT)
      have hDQ : D.coeff Q = 0 := by
        simpa only [AlgebraicGeometry.WeilDivisor.mem_support_iff, not_not] using hQnotD
      simp only [hQT, ↓reduceIte, hDQ, zero_sub]
      exact hf ⟨Q, hQT⟩
    · simp only [hQT, ↓reduceIte, sub_zero]
      exact mem_riemannRochSpace_iff.mp f.2 Q
  · intro hf ⟨P, hPT⟩
    have hPnotD : P ∉ D.support := fun h ↦ hDS h (hTS hPT)
    have hDP : D.coeff P = 0 := by
      simpa only [AlgebraicGeometry.WeilDivisor.mem_support_iff, not_not] using hPnotD
    have h1 := hf P
    simpa only [AlgebraicGeometry.WeilDivisor.coeff_sub, hsum_coeff P, hPT, ↓reduceIte, hDP,
      zero_sub] using h1

/-- Surjectivity of `riemannRochReduction` when the shifted divisor has degree at least `C`. -/
theorem surjective_riemannRochReduction_of_deg_ge [Finite k] (hF : IsFunctionField k F)
    {C : ℤ}
    (hC : ∀ D E : Divisor k F,
      C ≤ Divisor.degree (D - E) → C ≤ Divisor.degree D →
      (Divisor.dim (D - E) : ℤ) = (Divisor.dim D : ℤ) - Divisor.degree E)
    {S : Set (Place k F)} {D : Divisor k F}
    (hDS : (D.support : Set (Place k F)) ⊆ Sᶜ)
    (T : Finset (Place k F)) (hTS : (T : Set (Place k F)) ⊆ S) (e : Place k F → ℕ)
    (hdeg : C ≤ Divisor.degree D - ∑ P ∈ T, (e P : ℤ) * P.degree) :
    Function.Surjective (riemannRochReduction hDS T hTS e) := by
  classical
  let E : Divisor k F := ∑ P ∈ T, (e P : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun P _ ↦
    smul_nonneg (Nat.cast_nonneg (e P)) (AlgebraicGeometry.WeilDivisor.ofPoint_nonneg P)
  have hE_deg : Divisor.degree E = ∑ P ∈ T, (e P : ℤ) * P.degree := by
    simp only [E, map_sum, Divisor.degree_zsmul, Divisor.degree_ofPoint]
  have hDE_deg : C ≤ Divisor.degree (D - E) := by rw [Divisor.degree_sub, hE_deg]; exact hdeg
  have hD_deg : C ≤ Divisor.degree D := by
    have := Divisor.degree_nonneg hE_nonneg
    rw [← hE_deg] at hdeg
    linarith
  have hdim_sub := hC D E hDE_deg hD_deg
  let φ := riemannRochReduction hDS T hTS e
  have hker_sub : LinearMap.ker φ =
      (riemannRochSpace (D - E)).submoduleOf (riemannRochSpace D) := by
    ext f; rw [ker_riemannRochReduction]; rfl
  have hle : riemannRochSpace (D - E) ≤ riemannRochSpace D :=
    riemannRochSpace_mono (sub_le_self D hE_nonneg)
  have hfinD := finiteDimensional_riemannRochSpace hF D
  have _ := finiteDimensional_riemannRochSpace hF (D - E)
  have hker_rank : Module.finrank k (LinearMap.ker φ) = Divisor.dim (D - E) := by
    rw [hker_sub, (Submodule.submoduleOfEquivOfLe hle).finrank_eq, Divisor.dim_def]
  have hquot_codim : Module.finrank k (LinearMap.range φ) + Divisor.dim (D - E) =
      Divisor.dim D := by
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    rwa [hker_rank, ← Divisor.dim_def] at hr
  have hrange_finrank : (Module.finrank k (LinearMap.range φ) : ℤ) = Divisor.degree E := by omega
  have hfin_comp : ∀ P : T, FiniteDimensional k
      (P.1.completionPlace.integers ⧸ completionIdealPow P.1 (e P.1)) := fun P ↦ by
    have _ := finite_quotient_completionIdealPow hF P.1 (e P.1)
    exact Module.Finite.of_finite
  have hcomp_rank : ∀ P : T,
      Module.finrank k (P.1.completionPlace.integers ⧸ completionIdealPow P.1 (e P.1)) =
        e P.1 * P.1.degree := fun P ↦ by
    have _ := hfin_comp P
    have hcard := natCard_quotient_completionIdealPow hF P.1 (e P.1)
    rw [Module.natCard_eq_pow_finrank (K := k)] at hcard
    exact Nat.pow_right_injective Finite.one_lt_card hcard
  have hcodom_finrank : Module.finrank k
      (∀ P : T, (P.1.completionPlace.integers ⧸ completionIdealPow P.1 (e P.1))) =
      ∑ P : T, e P.1 * P.1.degree := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun P _ ↦ hcomp_rank P
  let _ : FiniteDimensional k
      (∀ P : T, (P.1.completionPlace.integers ⧸ completionIdealPow P.1 (e P.1))) :=
    Module.Finite.pi
  have hsum_eq : (∑ P : T, (e P.1 : ℤ) * P.1.degree) =
      ((∑ P : T, e P.1 * P.1.degree : ℕ) : ℤ) := by push_cast; rfl
  have hsum_eq' : (∑ P : T, (e P.1 : ℤ) * P.1.degree) = Divisor.degree E := by
    rw [hE_deg, ← Finset.sum_coe_sort T (fun P ↦ (e P : ℤ) * P.degree)]
  have hrange_eq_top : LinearMap.range φ = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have h1 : (Module.finrank k (LinearMap.range φ) : ℤ) =
        (Module.finrank k
          (∀ P : T, (P.1.completionPlace.integers ⧸ completionIdealPow P.1 (e P.1))) : ℤ) := by
      rw [hrange_finrank, hcodom_finrank, ← hsum_eq, hsum_eq']
    exact_mod_cast h1
  intro y
  exact LinearMap.mem_range.mp (hrange_eq_top ▸ Submodule.mem_top)

/-- Helper relating the Haar measure of a level-`e` cylinder to the cardinality of its image
in the finite quotient `(Fin d → P.completionPlace.integers ⧸ completionIdealPow P e)`. -/
private theorem placeProductHaarMeasure_cylinder_eq_card_div [Finite k]
    (hF : IsFunctionField k F) (P : Place k F) (d e : ℕ)
    {C : Set (Fin d → P.completionPlace.integers)} (hC : IsCylinderAtLevel P d e C) :
    (placeProductHaarMeasure hF P d C).toReal =
      (Nat.card {q : Fin d → (P.completionPlace.integers ⧸ completionIdealPow P e) //
          ∃ x ∈ C, ∀ i, Ideal.Quotient.mk (completionIdealPow P e) (x i) = q i} : ℝ) /
        ((Nat.card k : ℝ) ^ (e * P.degree * d)) := by
  classical
  have _ := secondCountableTopology_completionIntegers hF P
  have _ := isProbabilityMeasure_placeProductHaarMeasure hF P d
  have _ := finite_quotient_completionIdealPow hF P e
  let _ : Fintype (P.completionPlace.integers ⧸ completionIdealPow P e) := Fintype.ofFinite _
  let Q := Fin d → (P.completionPlace.integers ⧸ completionIdealPow P e)
  let qmk : (Fin d → P.completionPlace.integers) → Q :=
    fun x i ↦ Ideal.Quotient.mk (completionIdealPow P e) (x i)
  let rep : Q → (Fin d → P.completionPlace.integers) := fun q i ↦ Quotient.out (q i)
  let coset : Q → Set (Fin d → P.completionPlace.integers) :=
    fun q ↦ {x | ∀ i, x i - rep q i ∈ completionIdealPow P e}
  have hqmk_rep : ∀ q, qmk (rep q) = q := fun q ↦ funext fun i ↦ by simp [qmk, rep]
  have hmem_coset_iff : ∀ q x, x ∈ coset q ↔ qmk x = q := fun q x ↦ by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    change x i - Quotient.out (q i) ∈ completionIdealPow P e ↔
      Ideal.Quotient.mk (completionIdealPow P e) (x i) = q i
    rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
  let Fq : Finset Q := Finset.univ.filter fun q ↦ rep q ∈ C
  have hC_eq : C = ⋃ q ∈ Fq, coset q := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Fq, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨qmk x, ?_, (hmem_coset_iff (qmk x) x).mpr rfl⟩
      exact (hC (rep (qmk x)) x fun i ↦
        Ideal.Quotient.eq.mp (congrFun (hqmk_rep (qmk x)) i)).mpr hx
    · rintro ⟨q, hrep, hxc⟩
      exact (hC x (rep q) hxc).mpr hrep
  have hdisj : (Fq : Set Q).PairwiseDisjoint coset := by
    intro q₁ _ q₂ _ hne
    change Disjoint (coset q₁) (coset q₂)
    rw [Set.disjoint_left]
    intro x h1 h2
    rw [hmem_coset_iff] at h1 h2
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ q ∈ Fq, MeasurableSet (coset q) := fun q _ ↦ by
    have hcyl : IsCylinderAtLevel P d e (coset q) := fun x y hxy ↦ by
      rw [hmem_coset_iff, hmem_coset_iff, show qmk x = qmk y from
        funext fun i ↦ Ideal.Quotient.eq.mpr (hxy i)]
    exact (isClopen_of_isCylinderAtLevel P d e hcyl).isOpen.measurableSet
  have hμC : placeProductHaarMeasure hF P d C =
      ∑ _q ∈ Fq, ((Nat.card k : ENNReal) ^ (e * P.degree * d))⁻¹ := by
    rw [hC_eq, measure_biUnion_finset hdisj hmeas]
    exact Finset.sum_congr rfl fun q _ ↦
      placeProductHaarMeasure_coset_completionIdealPow hF P d e (rep q)
  have hμC_real : (placeProductHaarMeasure hF P d C).toReal =
      (Fq.card : ℝ) / ((Nat.card k : ℝ) ^ (e * P.degree * d)) := by
    rw [hμC, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, div_eq_mul_inv]
  have hFq_card : Fq.card =
      Nat.card {q : Q // ∃ x ∈ C, ∀ i, Ideal.Quotient.mk (completionIdealPow P e) (x i) = q i} := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ ?_)
    simp only [Finset.mem_coe, Fq, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hrep ↦ ⟨rep q, hrep, fun i ↦ congrFun (hqmk_rep q) i⟩, fun ⟨x, hxC, hxq⟩ ↦ ?_⟩
    have hdiff : ∀ i, rep q i - x i ∈ completionIdealPow P e := fun i ↦ by
      apply Ideal.Quotient.eq.mp
      calc Ideal.Quotient.mk (completionIdealPow P e) (rep q i)
          = q i := congrFun (hqmk_rep q) i
        _ = Ideal.Quotient.mk (completionIdealPow P e) (x i) := (hxq i).symm
    exact (hC (rep q) x hdiff).mpr hxC
  rw [hμC_real, hFq_card]

/-- Exact congruence fiber counting formula for `d`-tuples of sections in `riemannRochSpace D`
satisfying level-`e` cylinder conditions at `T ⊆ S`. -/
theorem card_riemannRochTuple_preimage_cylinders [Finite k] (hF : IsFunctionField k F)
    {C : ℤ}
    (hC : ∀ D E : Divisor k F,
      C ≤ Divisor.degree (D - E) → C ≤ Divisor.degree D →
      (Divisor.dim (D - E) : ℤ) = (Divisor.dim D : ℤ) - Divisor.degree E)
    {S : Set (Place k F)} {D : Divisor k F}
    (hDS : (D.support : Set (Place k F)) ⊆ Sᶜ)
    (T : Finset (Place k F)) (hTS : (T : Set (Place k F)) ⊆ S) (e : Place k F → ℕ)
    (hdeg : C ≤ Divisor.degree D - ∑ P ∈ T, (e P : ℤ) * P.degree)
    (d : ℕ) (U : ∀ P ∈ T, Set (Fin d → P.completionPlace.integers))
    (hU : ∀ (P : Place k F) (hP : P ∈ T), IsCylinderAtLevel P d (e P) (U P hP)) :
    (Nat.card {a : Fin d → riemannRochSpace D //
        ∀ (P : Place k F) (hP : P ∈ T),
          (fun i ↦ P.completionIntegersEmbedding
            ⟨(a i : F), mem_integers_of_mem_riemannRochSpace (fun h ↦ hDS h (hTS hP))
              (a i).2⟩) ∈ U P hP} : ℝ) /
      ((Nat.card k : ℝ) ^ (Divisor.dim D * d)) =
      ∏ P ∈ T.attach, (placeProductHaarMeasure hF P.1 d (U P.1 P.2)).toReal := by
  classical
  let φ := riemannRochReduction hDS T hTS e
  have hsurj : Function.Surjective φ :=
    surjective_riemannRochReduction_of_deg_ge hF hC hDS T hTS e hdeg
  let Q := ∀ P : T, (P.1.completionPlace.integers ⧸ completionIdealPow P.1 (e P.1))
  let Φ : (Fin d → riemannRochSpace D) →ₗ[k] (Fin d → Q) :=
    LinearMap.pi fun i ↦ φ.comp (LinearMap.proj i)
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    choose x hx using fun i ↦ hsurj (y i)
    exact ⟨x, funext fun i ↦ hx i⟩
  have hfin_RR : Finite (riemannRochSpace D) := by
    have _ := finiteDimensional_riemannRochSpace hF D
    exact Module.finite_of_finite k
  have _ : ∀ P : T, Finite (P.1.completionPlace.integers ⧸ completionIdealPow P.1 (e P.1)) :=
    fun P ↦ finite_quotient_completionIdealPow hF P.1 (e P.1)
  have hfin_Q : Finite Q := Pi.finite
  let _ : Fintype (riemannRochSpace D) := Fintype.ofFinite _
  let _ : Fintype Q := Fintype.ofFinite _
  let _ : Fintype (Fin d → Q) := inferInstance
  let _ : Finite (LinearMap.ker Φ) := Subtype.finite
  let _ : Fintype (LinearMap.ker Φ) := Fintype.ofFinite _
  have hfiber_card : ∀ y : Fin d → Q,
      Nat.card {a : Fin d → riemannRochSpace D // Φ a = y} = Nat.card (LinearMap.ker Φ) := by
    intro y
    obtain ⟨a₀, ha₀⟩ := hΦ_surj y
    refine Nat.card_congr
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a - a₀, by simp [LinearMap.mem_ker, ha, ha₀]⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨z + a₀, by rw [LinearMap.mem_ker] at hz; simp [hz, ha₀]⟩
        left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (sub_add_cancel a a₀)
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (add_sub_cancel_right z a₀) }
  have htot_card : Nat.card (Fin d → riemannRochSpace D) =
      Nat.card (Fin d → Q) * Nat.card (LinearMap.ker Φ) := by
    have hsplit_tot : (Fin d → riemannRochSpace D) ≃
        (Σ y : Fin d → Q, {a : Fin d → riemannRochSpace D // Φ a = y}) :=
      (Equiv.sigmaFiberEquiv Φ).symm
    rw [Nat.card_congr hsplit_tot, Nat.card_sigma]
    simp only [hfiber_card, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
  let QP (P : T) := Fin d → (P.1.completionPlace.integers ⧸ completionIdealPow P.1 (e P.1))
  let BP (P : T) : Set (QP P) :=
    {q | ∃ x ∈ U P.1 P.2, ∀ i, Ideal.Quotient.mk (completionIdealPow P.1 (e P.1)) (x i) = q i}
  let B : Set (Fin d → Q) := {y | ∀ P : T, (fun i ↦ y i P) ∈ BP P}
  let A_set : Set (Fin d → riemannRochSpace D) :=
    {a | ∀ (P : Place k F) (hP : P ∈ T),
      (fun i ↦ P.completionIntegersEmbedding
        ⟨(a i : F), mem_integers_of_mem_riemannRochSpace (fun h ↦ hDS h (hTS hP))
          (a i).2⟩) ∈ U P hP}
  have hA_iff : ∀ a, a ∈ A_set ↔ Φ a ∈ B := fun a ↦ by
    simp only [A_set, B, BP, Set.mem_ofPred_eq]
    refine ⟨fun ha P ↦ ⟨fun i ↦ P.1.completionIntegersEmbedding
        ⟨(a i : F), mem_integers_of_mem_riemannRochSpace (fun h ↦ hDS h (hTS P.2))
          (a i).2⟩, ha P.1 P.2, fun i ↦ rfl⟩,
      fun ha P hP ↦ ?_⟩
    obtain ⟨x, hxU, hxq⟩ := ha ⟨P, hP⟩
    exact (hU P hP _ x fun i ↦ Ideal.Quotient.eq.mp (hxq i).symm).mpr hxU
  have hcard_A : Nat.card A_set = Nat.card B * Nat.card (LinearMap.ker Φ) := by
    let ψ : A_set → B := fun a ↦ ⟨Φ a.1, (hA_iff a.1).mp a.2⟩
    have hsplit : A_set ≃ (Σ y : B, {a : A_set // ψ a = y}) := (Equiv.sigmaFiberEquiv ψ).symm
    rw [Nat.card_congr hsplit, Nat.card_sigma]
    have hconst : ∀ y : B,
        Nat.card {a : A_set // ψ a = y} = Nat.card (LinearMap.ker Φ) := fun y ↦ by
      rw [← hfiber_card y.1]
      exact Nat.card_congr
        { toFun := fun ⟨⟨a, _⟩, h⟩ ↦ ⟨a, congrArg Subtype.val h⟩
          invFun := fun ⟨a, h⟩ ↦ ⟨⟨a, (hA_iff a).mpr (h ▸ y.2)⟩, Subtype.ext h⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    simp only [hconst, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hcard_RRd : ((Nat.card (Fin d → riemannRochSpace D) : ℕ) : ℝ) =
      (Nat.card k : ℝ) ^ (Divisor.dim D * d) := by
    have h1 : Nat.card (Fin d → riemannRochSpace D) = Nat.card k ^ (Divisor.dim D * d) := by
      rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        natCard_riemannRochSpace hF D, ← pow_mul]
    rw [h1, Nat.cast_pow]
  let swapEqv : (Fin d → Q) ≃ ∀ P : T, QP P := Equiv.piComm (fun _ P ↦ _)
  have hB_iff : ∀ y, y ∈ B ↔ swapEqv y ∈ Set.univ.pi BP := fun _ ↦ by
    simp only [B, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]; rfl
  have hcard_B : Nat.card B = ∏ P : T, Nat.card (BP P) := by
    have h1 : B ≃ Set.univ.pi BP :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨swapEqv y, (hB_iff y).mp hy⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨swapEqv.symm z, (hB_iff (swapEqv.symm z)).mpr (by simpa using hz)⟩
        left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (swapEqv.symm_apply_apply y)
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (swapEqv.apply_symm_apply z) }
    rw [Nat.card_congr h1, Nat.card_congr (Equiv.Set.univPi BP), Nat.card_pi]
  have hcard_Q : Nat.card (Fin d → Q) = ∏ P : T, Nat.card (QP P) := by
    rw [Nat.card_congr swapEqv, Nat.card_pi]
  have hcard_QP : ∀ P : T, Nat.card (QP P) = Nat.card k ^ (e P.1 * P.1.degree * d) := fun P ↦ by
    rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      natCard_quotient_completionIdealPow hF P.1 (e P.1), ← pow_mul]
  have hker_pos : (0 : ℝ) < Nat.card (LinearMap.ker Φ) := by
    exact_mod_cast (Nat.card_pos (α := LinearMap.ker Φ))
  calc (Nat.card A_set : ℝ) / ((Nat.card k : ℝ) ^ (Divisor.dim D * d))
      = ((Nat.card B * Nat.card (LinearMap.ker Φ) : ℕ) : ℝ) /
          ((Nat.card (Fin d → Q) * Nat.card (LinearMap.ker Φ) : ℕ) : ℝ) := by
        rw [hcard_A, ← hcard_RRd, htot_card]
    _ = (Nat.card B : ℝ) / (Nat.card (Fin d → Q) : ℝ) := by
        push_cast; rw [mul_div_mul_right _ _ hker_pos.ne']
    _ = (∏ P : T, (Nat.card (BP P) : ℝ)) / (∏ P : T, (Nat.card (QP P) : ℝ)) := by
        rw [hcard_B, hcard_Q, Nat.cast_prod, Nat.cast_prod]
    _ = ∏ P : T, (Nat.card (BP P) : ℝ) / (Nat.card (QP P) : ℝ) := by
        rw [← Finset.prod_div_distrib]
    _ = ∏ P ∈ T.attach,
          (Nat.card (BP P) : ℝ) / ((Nat.card k : ℝ) ^ (e P.1 * P.1.degree * d)) := by
        refine Finset.prod_congr rfl fun P _ ↦ ?_
        rw [hcard_QP P]; push_cast; rfl
    _ = ∏ P ∈ T.attach, (placeProductHaarMeasure hF P.1 d (U P.1 P.2)).toReal :=
        Finset.prod_congr rfl fun P _ ↦
          (placeProductHaarMeasure_cylinder_eq_card_div hF P.1 d (e P.1) (hU P.1 P.2)).symm

/-- Product-formula bound: for any nonzero `f ∈ riemannRochSpace D` (`0 ≤ D`), the sum of
`P.degree * P.ord f` over any finite set `T` of places with `0 ≤ P.ord f`
is at most `Divisor.degree D`. -/
theorem sum_degree_mul_ord_le_degree_of_mem_riemannRochSpace (hF : IsFunctionField k F)
    {D : Divisor k F} (hD : 0 ≤ D) {f : F} (hf0 : f ≠ 0) (hfD : f ∈ riemannRochSpace D)
    {T : Finset (Place k F)} (hT : ∀ P ∈ T, 0 ≤ P.ord f) :
    ∑ P ∈ T, (P.degree : ℤ) * P.ord f ≤ Divisor.degree D := by
  classical
  let u := Units.mk0 f hf0
  have hzeros : ∑ P ∈ T, (P.degree : ℤ) * P.ord f ≤ Divisor.degree (Divisor.zeros hF u) := by
    have hcoeff : ∀ P ∈ T, (P.degree : ℤ) * P.ord f =
        (Divisor.zeros hF u).coeff P * P.degree := fun P hP ↦ by
      rw [Divisor.coeff_zeros, Units.val_mk0, max_eq_left (hT P hP), mul_comm]
    rw [Finset.sum_congr rfl hcoeff, Divisor.degree_eq_sum_support]
    have hsplit : ∑ P ∈ T, (Divisor.zeros hF u).coeff P * P.degree =
        ∑ P ∈ T.filter (fun P ↦ P ∈ (Divisor.zeros hF u).support),
          (Divisor.zeros hF u).coeff P * P.degree := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun P hPT hPnot ↦ ?_).symm
      have h0 : (Divisor.zeros hF u).coeff P = 0 := by
        by_contra hne
        exact hPnot (Finset.mem_filter.mpr
          ⟨hPT, AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr hne⟩)
      rw [h0, zero_mul]
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun P hP ↦ (Finset.mem_filter.mp hP).2) fun P _ _ ↦
      mul_nonneg (AlgebraicGeometry.WeilDivisor.coeff_nonneg (Divisor.zeros_nonneg hF u) P)
        (Int.natCast_nonneg P.degree)
  calc ∑ P ∈ T, (P.degree : ℤ) * P.ord f
      ≤ Divisor.degree (Divisor.zeros hF u) := hzeros
    _ = Divisor.degree (Divisor.poles hF u) := Divisor.degree_zeros_eq_degree_poles hF u
    _ ≤ Divisor.degree D := Divisor.degree_le_of_le
        ((poles_le_iff_mem_riemannRochSpace hF hD u).mpr hfD)

/-- Corollary: the number of places of degree `> d₀` at which a nonzero `f ∈ riemannRochSpace D`
has order `≥ e` is at most `(Divisor.degree D).toNat / (e * (d₀ + 1))`. -/
theorem card_places_deg_gt_of_mem_riemannRochSpace (hF : IsFunctionField k F)
    {D : Divisor k F} (hD : 0 ≤ D) {f : F} (hf0 : f ≠ 0) (hfD : f ∈ riemannRochSpace D)
    {d₀ e : ℕ} (he : 0 < e)
    (T : Finset (Place k F)) (hT_deg : ∀ P ∈ T, d₀ < P.degree)
    (hT_ord : ∀ P ∈ T, (e : ℤ) ≤ P.ord f) :
    T.card ≤ (Divisor.degree D).toNat / (e * (d₀ + 1)) := by
  have hord_nonneg : ∀ P ∈ T, 0 ≤ P.ord f := fun P hP ↦
    (Int.natCast_nonneg e).trans (hT_ord P hP)
  have hsum := sum_degree_mul_ord_le_degree_of_mem_riemannRochSpace hF hD hf0 hfD hord_nonneg
  have hlow : (T.card : ℤ) * ((e * (d₀ + 1) : ℕ) : ℤ) ≤ ∑ P ∈ T, (P.degree : ℤ) * P.ord f := by
    rw [show (T.card : ℤ) * ((e * (d₀ + 1) : ℕ) : ℤ) =
        ∑ _P ∈ T, ((e * (d₀ + 1) : ℕ) : ℤ) from by rw [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have h1 : (d₀ + 1 : ℤ) ≤ P.degree := by exact_mod_cast hT_deg P hP
    have h2 : (e : ℤ) ≤ P.ord f := hT_ord P hP
    push_cast; nlinarith
  have hmul : T.card * (e * (d₀ + 1)) ≤ (Divisor.degree D).toNat := by
    have hle : (T.card : ℤ) * ((e * (d₀ + 1) : ℕ) : ℤ) ≤ (Divisor.degree D).toNat := by
      rw [Int.toNat_of_nonneg (Divisor.degree_nonneg hD)]; exact hlow.trans hsum
    exact_mod_cast hle
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos he (Nat.succ_pos d₀))).mpr hmul

/-- Convergence of the global function-field zeta series at integer values `s ≥ 2`:
`∑' P : Place k F, ((Nat.card k : ℝ) ^ (s * P.degree))⁻¹` is summable. -/
theorem summable_inv_card_pow_mul_degree [Finite k] (hF : IsFunctionField k F)
    {s : ℕ} (hs : 2 ≤ s) :
    Summable fun P : Place k F ↦ ((Nat.card k : ℝ) ^ (s * P.degree))⁻¹ := by
  classical
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  let e := RatFunc.algEquivOfTranscendental x hx
  let _ : Algebra (RatFunc k) k⟮x⟯ := e.toRingEquiv.toRingHom.toAlgebra
  let _ := ratFuncAlgebraOfTranscendental hx
  have _ : IsScalarTower (RatFunc k) k⟮x⟯ F := .of_algebraMap_eq fun r ↦ by
    rw [algebraMap_ratFuncAlgebraOfTranscendental_apply]; rfl
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have _ : Module.Finite (RatFunc k) k⟮x⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) k⟮x⟯) e.surjective
  have _ : FiniteDimensional (RatFunc k) F := Module.Finite.trans k⟮x⟯ F
  have hq1 : (1 : ℝ) < Nat.card k := by exact_mod_cast Finite.one_lt_card (α := k)
  have hrat_deg : ∀ d : ℕ, 1 ≤ d →
      (Nat.card {Q : Place k (RatFunc k) // Q.degree = d} : ℝ) ≤
        (Nat.card k : ℝ) ^ d + 1 := by
    intro d _
    let eqv : Polynomial.degreeLT k d ≃ₗ[k] (Fin d → k) := Polynomial.degreeLTEquiv k d
    have _ : FiniteDimensional k (Polynomial.degreeLT k d) := Module.Finite.equiv eqv.symm
    have _ : Finite (Polynomial.degreeLT k d) := Module.finite_of_finite k
    let _ : Fintype (Polynomial.degreeLT k d) := Fintype.ofFinite _
    let S_d := {Q : Place k (RatFunc k) // Q.degree = d}
    let polyMap : {p : {q : Polynomial k // q.Monic ∧ Irreducible q} //
        (p.1 : Polynomial k).natDegree = d} → Polynomial.degreeLT k d := fun ⟨p, hpdeg⟩ ↦
      ⟨p.1 - Polynomial.X ^ d, by
        rw [Polynomial.mem_degreeLT]
        have hpne : (p.1 : Polynomial k) ≠ 0 := p.2.1.ne_zero
        have hdeg_eq : (p.1 : Polynomial k).degree = (Polynomial.X ^ d : Polynomial k).degree := by
          rw [Polynomial.degree_eq_natDegree hpne, hpdeg, Polynomial.degree_X_pow]
        have hlc_eq : (p.1 : Polynomial k).leadingCoeff =
            (Polynomial.X ^ d : Polynomial k).leadingCoeff := by
          rw [p.2.1.leadingCoeff, (Polynomial.monic_X_pow d).leadingCoeff]
        have hsub := Polynomial.degree_sub_lt_left hdeg_eq hpne hlc_eq
        rwa [Polynomial.degree_eq_natDegree hpne, hpdeg] at hsub⟩
    let inj : S_d → Option (Polynomial.degreeLT k d) := fun Q ↦
      match h : (Place.ratFuncEquivMonicIrreducible k).symm Q.1 with
      | none => none
      | some p => some (polyMap ⟨p, by
          have hQeq : Q.1 = Place.adicOfIrreducible p.2.2 := by
            simpa using congrArg (Place.ratFuncEquivMonicIrreducible k) h
          have hQdeg := Q.2; rwa [hQeq, Place.degree_adicOfIrreducible] at hQdeg⟩)
    have hinj : Function.Injective inj := by
      rintro ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ hEq
      dsimp only [inj] at hEq
      split at hEq <;> rename_i h₁
      · split at hEq <;> rename_i h₂
        · exact Subtype.ext ((Place.ratFuncEquivMonicIrreducible k).symm.injective
            (h₁.trans h₂.symm))
        · cases hEq
      · split at hEq <;> rename_i h₂
        · cases hEq
        · injection hEq with hEq'
          have hval : (_ : Polynomial k) - Polynomial.X ^ d = _ - Polynomial.X ^ d :=
            congrArg Subtype.val hEq'
          have hpEq : _ = _ := Subtype.ext (sub_left_inj.mp hval)
          exact Subtype.ext ((Place.ratFuncEquivMonicIrreducible k).symm.injective
            (h₁.trans (hpEq ▸ h₂.symm)))
    have hcard_le := Nat.card_le_card_of_injective inj hinj
    have hpoly_card : Nat.card (Polynomial.degreeLT k d) = Nat.card k ^ d := by
      rw [Module.natCard_eq_pow_finrank (K := k), eqv.finrank_eq, Module.finrank_fin_fun]
    have hopt_card : Nat.card (Option (Polynomial.degreeLT k d)) =
        Nat.card (Polynomial.degreeLT k d) + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
    rw [hopt_card, hpoly_card] at hcard_le; exact_mod_cast hcard_le
  have hfin_rat_deg : ∀ d : ℕ, Finite {Q : Place k (RatFunc k) // Q.degree = d} := fun d ↦ by
    have hsub : {Q : Place k (RatFunc k) | Q.degree = d} ⊆
        {Q : Place k (RatFunc k) | Q.degree ≤ d} := fun _ h ↦ le_of_eq h
    exact ((Place.finite_setOf_degree_le_ratFunc k d).subset hsub).to_subtype
  have hQ_summable : Summable fun Q : Place k (RatFunc k) ↦
      ((Nat.card k : ℝ) ^ (s * Q.degree))⁻¹ := by
    let g : (Σ d : ℕ, {Q : Place k (RatFunc k) // Q.degree = d}) → ℝ :=
      fun ⟨d, _⟩ ↦ ((Nat.card k : ℝ) ^ (s * d))⁻¹
    have hg_sum : Summable g := by
      refine summable_sigma_of_nonneg (fun _ ↦ by positivity) |>.mpr ⟨fun d ↦ ?_, ?_⟩
      · let _ : Fintype {Q : Place k (RatFunc k) // Q.degree = d} :=
          @Fintype.ofFinite _ (hfin_rat_deg d)
        exact (hasSum_fintype _).summable
      · have hbound_tsum : ∀ d : ℕ,
            (∑' _Q : {Q : Place k (RatFunc k) // Q.degree = d}, ((Nat.card k : ℝ) ^ (s * d))⁻¹) ≤
              2 * ((Nat.card k : ℝ) ^ ((s - 1 : ℕ)))⁻¹ ^ d := fun d ↦ by
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · have _ : IsEmpty {Q : Place k (RatFunc k) // Q.degree = 0} :=
              ⟨fun ⟨Q, hQ⟩ ↦ by
                have := Q.one_le_degree_of_isFunctionField (IsFunctionField.ratFunc k); omega⟩
            simp
          · let _ : Fintype {Q : Place k (RatFunc k) // Q.degree = d} :=
              @Fintype.ofFinite _ (hfin_rat_deg d)
            rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
              ← Nat.card_eq_fintype_card]
            have h2 : (Nat.card k : ℝ) ^ d + 1 ≤ 2 * (Nat.card k : ℝ) ^ d := by
              have : (1 : ℝ) ≤ (Nat.card k : ℝ) ^ d := one_le_pow₀ hq1.le; linarith
            refine (mul_le_mul_of_nonneg_right ((hrat_deg d hd).trans h2) (by positivity)).trans_eq
              ?_
            have hs1 : s * d = d + (s - 1) * d := by
              calc s * d = (1 + (s - 1)) * d := by rw [Nat.add_sub_cancel' (by omega)]
                _ = d + (s - 1) * d := by ring
            rw [hs1, pow_add, mul_inv, ← mul_assoc, mul_assoc 2, mul_inv_cancel₀ (by positivity),
              mul_one, pow_mul, inv_pow]
        have hr_lt : ((Nat.card k : ℝ) ^ (s - 1))⁻¹ < 1 :=
          inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega))
        exact Summable.of_nonneg_of_le (fun d ↦ tsum_nonneg fun _ ↦ by positivity)
          hbound_tsum ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left 2)
    refine ((Equiv.sigmaFiberEquiv (fun Q : Place k (RatFunc k) ↦ Q.degree)).summable_iff).mp ?_
    convert hg_sum using 1; ext ⟨d, ⟨Q, hQ⟩⟩; simp [g, hQ]
  let rest : Place k F → Place k (RatFunc k) := fun P ↦ P.restrict k (RatFunc k)
  let gF : (Σ Q : Place k (RatFunc k), {P : Place k F // rest P = Q}) → ℝ :=
    fun p ↦ ((Nat.card k : ℝ) ^ (s * p.2.1.degree))⁻¹
  have hfin_fib : ∀ Q : Place k (RatFunc k), Finite {P : Place k F // rest P = Q} :=
    fun Q ↦ (Place.finite_setOf_restrict_eq k (RatFunc k) Q).to_subtype
  have hgF_sum : Summable gF := by
    refine summable_sigma_of_nonneg (fun _ ↦ by positivity) |>.mpr ⟨fun Q ↦ ?_, ?_⟩
    · let _ : Fintype {P : Place k F // rest P = Q} := @Fintype.ofFinite _ (hfin_fib Q)
      exact (hasSum_fintype _).summable
    · have hle_tsum : ∀ Q : Place k (RatFunc k),
          (∑' P : {P : Place k F // rest P = Q}, ((Nat.card k : ℝ) ^ (s * P.1.degree))⁻¹) ≤
          (Module.finrank (RatFunc k) F : ℝ) * ((Nat.card k : ℝ) ^ (s * Q.degree))⁻¹ := fun Q ↦ by
        let _ : Fintype {P : Place k F // rest P = Q} := @Fintype.ofFinite _ (hfin_fib Q)
        rw [tsum_fintype]
        have hterm : ∀ P : {P : Place k F // rest P = Q},
            ((Nat.card k : ℝ) ^ (s * P.1.degree))⁻¹ ≤ ((Nat.card k : ℝ) ^ (s * Q.degree))⁻¹ := by
          intro P; refine inv_anti₀ (by positivity) (pow_le_pow_right₀ hq1.le ?_)
          have hdeg_le := Place.degree_restrict_le k (RatFunc k) P.1
          change (rest P.1).degree ≤ P.1.degree at hdeg_le; rw [P.2] at hdeg_le
          exact Nat.mul_le_mul_left s hdeg_le
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun P _ ↦ hterm P
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at hsum_le
        have hcard_Q : Nat.card {P : Place k F // rest P = Q} ≤ Module.finrank (RatFunc k) F := by
          have hncard :=
            Place.ncard_setOf_restrict_eq_le_finrank (k' := k) (F' := F) k (RatFunc k) Q
          rwa [← Nat.card_coe_set_eq] at hncard
        exact hsum_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Q) (by positivity))
      exact Summable.of_nonneg_of_le (fun Q ↦ tsum_nonneg fun _ ↦ by positivity)
        hle_tsum (hQ_summable.mul_left _)
  refine ((Equiv.sigmaFiberEquiv rest).summable_iff).mp ?_
  have hcomp : ((fun P : Place k F ↦ ((Nat.card k : ℝ) ^ (s * P.degree))⁻¹) ∘
      ⇑(Equiv.sigmaFiberEquiv rest)) = gF := by ext ⟨Q, ⟨P, hP⟩⟩; rfl
  rwa [hcomp]

end RiemannRochCongruence

end

end PaperLib.FunctionFieldDensity
