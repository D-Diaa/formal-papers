module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ring-Generic Lagrange Idempotents and Endomorphism Weight Projectors

This module develops ring-generic nodal polynomials, Lagrange interpolation basis polynomials,
Chinese Remainder orthogonal idempotents, and linear endomorphism eigenspace projectors over
arbitrary commutative rings `R` (without assuming `Field R` or `IsDomain R`), following Kratzer
(1980, Section 4) and Soulé (1985, Section 1.4). Requiring only that pairwise differences
`v i - v j` (`i ≠ j`) of the interpolation nodes are units in `R` (`PairwiseUnitNodes s v`), the
theory applies uniformly to rationals `ℚ`, factorial localizations `ℤ[1/N!]`, `ℓ`-adic integers
`ℤ_ℓ`, modular quotients `ℤ/ℓ^r ℤ` with zero divisors, and product rings.

## Main declarations

* `KTheory.AdamsProjector.LagrangeIdempotents.PairwiseUnitNodes`: predicate asserting that
  `v i - v j` is a unit in `R` for all distinct `i, j ∈ s`.
* `KTheory.AdamsProjector.LagrangeIdempotents.nodalPoly`,
  `KTheory.AdamsProjector.LagrangeIdempotents.lagrangeNum`,
  `KTheory.AdamsProjector.LagrangeIdempotents.lagrangeDenom`,
  `KTheory.AdamsProjector.LagrangeIdempotents.ringLagrangeBasis`: monic nodal polynomial,
  numerator polynomial, invertible denominator, and ring-generic Lagrange basis polynomial.
* `KTheory.AdamsProjector.LagrangeIdempotents.nodalPoly_dvd_of_eval_eq_zero`,
  `eq_zero_of_natDegree_lt_of_eval_eq_zero_of_pairwiseUnit`: divisibility by `nodalPoly s v`
  and polynomial uniqueness over arbitrary commutative rings.
* `KTheory.AdamsProjector.LagrangeIdempotents.sum_ringLagrangeBasis_eq_one`,
  `KTheory.AdamsProjector.LagrangeIdempotents.ringInterpolate`,
  `KTheory.AdamsProjector.LagrangeIdempotents.sum_C_mul_ringLagrangeBasis`: partition of unity
  and Lagrange polynomial interpolation over arbitrary commutative rings.
* `KTheory.AdamsProjector.LagrangeIdempotents.X_sub_C_mul_ringLagrangeBasis`,
  `KTheory.AdamsProjector.LagrangeIdempotents.nodalPoly_dvd_ringLagrangeBasis_sq_sub`,
  `KTheory.AdamsProjector.LagrangeIdempotents.nodalPoly_dvd_ringLagrangeBasis_mul_of_ne`,
  `KTheory.AdamsProjector.LagrangeIdempotents.quotientNodalPolyAlgEquivPi`: eigenvalue factor
  identity, orthogonal idempotents modulo `nodalPoly s v`, and Chinese Remainder `R`-algebra
  isomorphism `(R[X] ⧸ Ideal.span {nodalPoly s v}) ≃ₐ[R] (s → R)`.
* `KTheory.AdamsProjector.LagrangeIdempotents.endProjector`,
  `KTheory.AdamsProjector.LagrangeIdempotents.range_endProjector_eq_ker`,
  `KTheory.AdamsProjector.LagrangeIdempotents.moduleEquivPiEigenspace`,
  `KTheory.AdamsProjector.LagrangeIdempotents.eigenspace_projective`: endomorphism projector
  calculus, exact eigenspace range equality, internal direct-sum equivalence, and projectivity
  of weight eigenspaces.
* `KTheory.AdamsProjector.LagrangeIdempotents.adamsPowerNode`,
  `KTheory.AdamsProjector.LagrangeIdempotents.consecutiveNodes`,
  `KTheory.AdamsProjector.LagrangeIdempotents.pairwiseUnitNodes_consecutiveNodes_iff`:
  specializations to Adams power nodes `j ↦ k^j` and consecutive integer nodes
  `{1, ..., N + 1}`, together with concrete witnesses over `ℚ`, `ZMod 5`, and `ZMod 25`, and
  sharpness counterexamples over `ZMod 6` and `ℤ`.
-/

public section

namespace PaperLib.KTheory.AdamsProjector.LagrangeIdempotents

open Polynomial

/-! ### Pairwise-Unit Nodes and Ring-Generic Nodal Polynomials -/

section PairwiseUnitNodes

variable {R : Type*} [CommRing R] {ι : Type*}

/-- A finite indexed family of nodes `v : ι → R` on `s : Finset ι` has *pairwise unit
differences* if `v i - v j` is a unit in `R` for all distinct `i, j ∈ s`. -/
def PairwiseUnitNodes (s : Finset ι) (v : ι → R) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (v i - v j)

/-- Unfolding characterization of `PairwiseUnitNodes`. -/
theorem pairwiseUnitNodes_iff {s : Finset ι} {v : ι → R} :
    PairwiseUnitNodes s v ↔ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (v i - v j) := by exact Iff.rfl

/-- The empty node set trivially has pairwise unit differences. -/
@[scoped simp]
theorem pairwiseUnitNodes_empty (v : ι → R) : PairwiseUnitNodes (∅ : Finset ι) v :=
  fun i hi ↦ False.elim (Finset.notMem_empty i hi)

/-- Any singleton node set trivially has pairwise unit differences. -/
@[scoped simp]
theorem pairwiseUnitNodes_singleton (i : ι) (v : ι → R) :
    PairwiseUnitNodes ({i} : Finset ι) v := by
  intro a ha b hb hab
  rw [Finset.mem_singleton] at ha hb
  exact False.elim (hab (ha.trans hb.symm))

/-- Pairwise unit differences are inherited by subsets of the index finset. -/
theorem PairwiseUnitNodes.mono {s t : Finset ι} {v : ι → R}
    (hst : s ⊆ t) (h : PairwiseUnitNodes t v) : PairwiseUnitNodes s v :=
  fun i hi j hj hij ↦ h i (hst hi) j (hst hj) hij

/-- Removing an index preserves `PairwiseUnitNodes`. -/
theorem PairwiseUnitNodes.erase [DecidableEq ι] {s : Finset ι} {v : ι → R}
    (h : PairwiseUnitNodes s v) (i : ι) : PairwiseUnitNodes (s.erase i) v :=
  h.mono (Finset.erase_subset i s)

/-- Characterization of `PairwiseUnitNodes` under `Finset.insert`. -/
theorem pairwiseUnitNodes_insert_iff [DecidableEq ι] {s : Finset ι} {v : ι → R} {a : ι}
    (ha : a ∉ s) :
    PairwiseUnitNodes (insert a s) v ↔
      PairwiseUnitNodes s v ∧ ∀ j ∈ s, IsUnit (v a - v j) := by
  constructor
  · refine fun h ↦ ⟨h.mono (Finset.subset_insert a s), fun j hj ↦ ?_⟩
    exact h a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
      (fun h_eq ↦ ha (h_eq ▸ hj))
  · rintro ⟨hs, hu⟩ i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl | hi_s
    · rcases Finset.mem_insert.mp hj with rfl | hj_s
      · exact False.elim (hij rfl)
      · exact hu j hj_s
    · rcases Finset.mem_insert.mp hj with rfl | hj_s
      · have h_neg : v i - v j = -(v j - v i) := by ring
        rw [h_neg]
        exact (hu i hi_s).neg
      · exact hs i hi_s j hj_s hij

/-- Over any nontrivial commutative ring, pairwise unit differences force injectivity on `s`. -/
theorem PairwiseUnitNodes.injOn [Nontrivial R] {s : Finset ι} {v : ι → R}
    (h : PairwiseUnitNodes s v) : Set.InjOn v s := by
  intro i hi j hj hij_eq
  by_contra hij_ne
  have h_unit : IsUnit (v i - v j) := h i hi j hj hij_ne
  rw [hij_eq, sub_self] at h_unit
  exact not_isUnit_zero h_unit

/-- Ring homomorphisms preserve `PairwiseUnitNodes` across commutative rings. -/
theorem PairwiseUnitNodes.map {S : Type*} [CommRing S] (f : R →+* S)
    {s : Finset ι} {v : ι → R} (h : PairwiseUnitNodes s v) :
    PairwiseUnitNodes s (f ∘ v) := by
  intro i hi j hj hij
  have h_sub : (f ∘ v) i - (f ∘ v) j = f (v i - v j) := by
    simp only [Function.comp_apply, map_sub]
  rw [h_sub]
  exact (h i hi j hj hij).map f

end PairwiseUnitNodes

section FieldBridge

/-- Over a field `F`, `PairwiseUnitNodes s v` is equivalent to injectivity `Set.InjOn v s`. -/
theorem pairwiseUnitNodes_iff_injOn {F : Type*} [Field F] {ι : Type*}
    {s : Finset ι} {v : ι → F} : PairwiseUnitNodes s v ↔ Set.InjOn v s := by
  refine ⟨fun h ↦ h.injOn, fun hinj i hi j hj hij ↦ ?_⟩
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h_eq ↦ hij (hinj hi hj h_eq)))

end FieldBridge

section NodalAndBasisDefs

variable {R : Type*} [CommRing R] {ι : Type*}

/-- Monic nodal polynomial `∏ i ∈ s, (X - C (v i))` vanishing at all nodes `v i` (`i ∈ s`). -/
noncomputable def nodalPoly (s : Finset ι) (v : ι → R) : R[X] := ∏ i ∈ s, (X - C (v i))

/-- Identification of `nodalPoly` with `Lagrange.nodal`. -/
theorem nodalPoly_eq_nodal (s : Finset ι) (v : ι → R) : nodalPoly s v = Lagrange.nodal s v := by rfl

/-- The nodal polynomial of the empty set is `1`. -/
@[simp]
theorem nodalPoly_empty (v : ι → R) : nodalPoly (∅ : Finset ι) v = 1 := Finset.prod_empty

/-- The nodal polynomial of a singleton `{i}` is `X - C (v i)`. -/
@[simp]
theorem nodalPoly_singleton (i : ι) (v : ι → R) : nodalPoly ({i} : Finset ι) v = X - C (v i) :=
  Finset.prod_singleton _ _

/-- Inserting a fresh index multiplies `nodalPoly` by `X - C (v a)`. -/
theorem nodalPoly_insert [DecidableEq ι] {s : Finset ι} {v : ι → R} {a : ι} (ha : a ∉ s) :
    nodalPoly (insert a s) v = (X - C (v a)) * nodalPoly s v := Finset.prod_insert ha

/-- `nodalPoly s v` is monic over any commutative ring `R`. -/
theorem nodalPoly_monic (s : Finset ι) (v : ι → R) : (nodalPoly s v).Monic :=
  monic_prod_of_monic s (fun i ↦ X - C (v i)) (fun i _ ↦ monic_X_sub_C (v i))

/-- Over any nontrivial commutative ring, `nodalPoly s v` has `natDegree = s.card`. -/
@[simp]
theorem natDegree_nodalPoly [Nontrivial R] (s : Finset ι) (v : ι → R) :
    (nodalPoly s v).natDegree = s.card := by rw [nodalPoly_eq_nodal, Lagrange.natDegree_nodal]

/-- Over any commutative ring (including the zero ring), `(nodalPoly s v).natDegree ≤ s.card`. -/
theorem natDegree_nodalPoly_le (s : Finset ι) (v : ι → R) :
    (nodalPoly s v).natDegree ≤ s.card := by
  rcases subsingleton_or_nontrivial R with h_sub | h_nontriv
  · rw [Subsingleton.elim (nodalPoly s v) 0, natDegree_zero]
    exact Nat.zero_le s.card
  · rw [natDegree_nodalPoly]

/-- Over any nontrivial commutative ring, `nodalPoly s v` has degree `(s.card : WithBot ℕ)`. -/
@[simp]
theorem degree_nodalPoly [Nontrivial R] (s : Finset ι) (v : ι → R) :
    (nodalPoly s v).degree = s.card := by rw [nodalPoly_eq_nodal, Lagrange.degree_nodal]

/-- Pointwise evaluation formula for `nodalPoly s v`. -/
theorem eval_nodalPoly (s : Finset ι) (v : ι → R) (x : R) :
    (nodalPoly s v).eval x = ∏ i ∈ s, (x - v i) := by rw [nodalPoly_eq_nodal, Lagrange.eval_nodal]

/-- `nodalPoly s v` vanishes at every node `v i` for `i ∈ s`. -/
@[simp]
theorem eval_nodalPoly_at_node {s : Finset ι} {v : ι → R} {i : ι} (hi : i ∈ s) :
    (nodalPoly s v).eval (v i) = 0 := Lagrange.eval_nodal_at_node hi

/-- Base change of `nodalPoly` along a ring homomorphism `f : R →+* S`. -/
theorem map_nodalPoly {S : Type*} [CommRing S] (f : R →+* S) (s : Finset ι) (v : ι → R) :
    (nodalPoly s v).map f = nodalPoly s (f ∘ v) := by
  simp only [nodalPoly, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Function.comp_apply]

/-- Evaluating `nodalPoly t v` at `x` with unit differences `x - v j` (`j ∈ t`) gives a unit. -/
theorem isUnit_eval_nodalPoly_of_forall {t : Finset ι} {v : ι → R} {x : R}
    (hu : ∀ j ∈ t, IsUnit (x - v j)) : IsUnit ((nodalPoly t v).eval x) := by
  rw [eval_nodalPoly]
  exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one hu

/-- Lagrange numerator polynomial `∏ j ∈ s.erase i, (X - C (v j))` omitting node `i`. -/
noncomputable def lagrangeNum [DecidableEq ι] (s : Finset ι) (v : ι → R) (i : ι) : R[X] :=
  ∏ j ∈ s.erase i, (X - C (v j))

/-- `lagrangeNum s v i` is the nodal polynomial of `s.erase i`. -/
theorem lagrangeNum_eq_nodalPoly_erase [DecidableEq ι] (s : Finset ι) (v : ι → R) (i : ι) :
    lagrangeNum s v i = nodalPoly (s.erase i) v := by rfl

/-- On a singleton `{i}`, the numerator polynomial is `1`. -/
@[simp]
theorem lagrangeNum_singleton [DecidableEq ι] (i : ι) (v : ι → R) :
    lagrangeNum ({i} : Finset ι) v i = 1 := by
  rw [lagrangeNum, Finset.erase_singleton, Finset.prod_empty]

/-- Every numerator polynomial `lagrangeNum s v i` is monic. -/
theorem lagrangeNum_monic [DecidableEq ι] (s : Finset ι) (v : ι → R) (i : ι) :
    (lagrangeNum s v i).Monic := nodalPoly_monic (s.erase i) v

/-- Over a nontrivial ring, `lagrangeNum s v i` (`i ∈ s`) has `natDegree = s.card - 1`. -/
theorem natDegree_lagrangeNum [DecidableEq ι] [Nontrivial R] {s : Finset ι} {v : ι → R}
    {i : ι} (hi : i ∈ s) : (lagrangeNum s v i).natDegree = s.card - 1 := by
  rw [lagrangeNum_eq_nodalPoly_erase, natDegree_nodalPoly, Finset.card_erase_of_mem hi]

/-- Over any commutative ring, `(lagrangeNum s v i).natDegree ≤ s.card - 1` when `i ∈ s`. -/
theorem natDegree_lagrangeNum_le [DecidableEq ι] {s : Finset ι} {v : ι → R}
    {i : ι} (hi : i ∈ s) : (lagrangeNum s v i).natDegree ≤ s.card - 1 := by
  rw [lagrangeNum_eq_nodalPoly_erase, ← Finset.card_erase_of_mem hi]
  exact natDegree_nodalPoly_le (s.erase i) v

/-- Multiplying `lagrangeNum s v i` (`i ∈ s`) by `X - C (v i)` recovers `nodalPoly s v`. -/
theorem mul_lagrangeNum_eq_nodalPoly [DecidableEq ι] {s : Finset ι} {v : ι → R}
    {i : ι} (hi : i ∈ s) : (X - C (v i)) * lagrangeNum s v i = nodalPoly s v :=
  Finset.mul_prod_erase s (fun j ↦ X - C (v j)) hi

/-- `lagrangeNum s v i` vanishes at `v j` whenever `j ∈ s` and `i ≠ j`. -/
theorem eval_lagrangeNum_of_ne [DecidableEq ι] {s : Finset ι} {v : ι → R}
    {i j : ι} (hij : i ≠ j) (hj : j ∈ s) : (lagrangeNum s v i).eval (v j) = 0 :=
  eval_nodalPoly_at_node (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)

/-- Base change of `lagrangeNum` along a ring homomorphism `f : R →+* S`. -/
theorem map_lagrangeNum [DecidableEq ι] {S : Type*} [CommRing S] (f : R →+* S)
    (s : Finset ι) (v : ι → R) (i : ι) :
    (lagrangeNum s v i).map f = lagrangeNum s (f ∘ v) i := map_nodalPoly f (s.erase i) v

/-- Scalar Lagrange denominator `∏ j ∈ s.erase i, (v i - v j)`. -/
def lagrangeDenom [DecidableEq ι] (s : Finset ι) (v : ι → R) (i : ι) : R :=
  ∏ j ∈ s.erase i, (v i - v j)

/-- Evaluating `lagrangeNum s v i` at `v i` equals `lagrangeDenom s v i`. -/
theorem eval_lagrangeNum_self [DecidableEq ι] (s : Finset ι) (v : ι → R) (i : ι) :
    (lagrangeNum s v i).eval (v i) = lagrangeDenom s v i := eval_nodalPoly (s.erase i) v (v i)

/-- On a singleton `{i}`, the scalar denominator is `1`. -/
@[simp]
theorem lagrangeDenom_singleton [DecidableEq ι] (i : ι) (v : ι → R) :
    lagrangeDenom ({i} : Finset ι) v i = 1 := by
  rw [lagrangeDenom, Finset.erase_singleton, Finset.prod_empty]

/-- Base change of `lagrangeDenom` along a ring homomorphism `f : R →+* S`. -/
theorem map_lagrangeDenom [DecidableEq ι] {S : Type*} [CommRing S] (f : R →+* S)
    (s : Finset ι) (v : ι → R) (i : ι) :
    f (lagrangeDenom s v i) = lagrangeDenom s (f ∘ v) i := by
  simp only [lagrangeDenom, map_prod, map_sub, Function.comp_apply]

/-- Under `PairwiseUnitNodes s v`, `lagrangeDenom s v i` is a unit in `R` for every `i ∈ s`. -/
theorem PairwiseUnitNodes.isUnit_denom [DecidableEq ι] {s : Finset ι} {v : ι → R}
    (h : PairwiseUnitNodes s v) {i : ι} (hi : i ∈ s) : IsUnit (lagrangeDenom s v i) := by
  rw [lagrangeDenom]
  refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun j hj ↦ ?_
  rcases Finset.mem_erase.mp hj with ⟨hji, hj_s⟩
  exact h i hi j hj_s hji.symm

/-- Ring-generic Lagrange basis polynomial at `i`: equal to
`C (↑(h.isUnit_denom hi).unit⁻¹) * lagrangeNum s v i` when `i ∈ s`, and `0` when `i ∉ s`. -/
noncomputable def ringLagrangeBasis [DecidableEq ι] {s : Finset ι} {v : ι → R}
    (h : PairwiseUnitNodes s v) (i : ι) : R[X] :=
  if hi : i ∈ s then C (↑(h.isUnit_denom hi).unit⁻¹ : R) * lagrangeNum s v i else 0

/-- Formula for `ringLagrangeBasis h i` when `i ∈ s`. -/
theorem ringLagrangeBasis_of_mem [DecidableEq ι] {s : Finset ι} {v : ι → R}
    (h : PairwiseUnitNodes s v) {i : ι} (hi : i ∈ s) :
    ringLagrangeBasis h i = C (↑(h.isUnit_denom hi).unit⁻¹ : R) * lagrangeNum s v i :=
  dite_eq_left hi

/-- Outside `s`, `ringLagrangeBasis h i` vanishes identically. -/
@[simp]
theorem ringLagrangeBasis_of_notMem [DecidableEq ι] {s : Finset ι} {v : ι → R}
    (h : PairwiseUnitNodes s v) {i : ι} (hi : i ∉ s) : ringLagrangeBasis h i = 0 :=
  dite_eq_right hi

/-- On a singleton `{i}`, `ringLagrangeBasis` is the constant polynomial `1`. -/
@[simp]
theorem ringLagrangeBasis_singleton [DecidableEq ι] (i : ι) (v : ι → R) :
    ringLagrangeBasis (pairwiseUnitNodes_singleton i v) i = 1 := by
  have hi : i ∈ ({i} : Finset ι) := Finset.mem_singleton_self i
  rw [ringLagrangeBasis_of_mem _ hi, lagrangeNum_singleton, mul_one]
  have h_inv : (↑((pairwiseUnitNodes_singleton i v).isUnit_denom hi).unit⁻¹ : R) = 1 := by
    apply ((pairwiseUnitNodes_singleton i v).isUnit_denom hi).mul_left_cancel
    rw [IsUnit.mul_val_inv, lagrangeDenom_singleton, mul_one]
  rw [h_inv, map_one]

/-- Base-change functoriality of `ringLagrangeBasis` along any `f : R →+* S`. -/
theorem map_ringLagrangeBasis [DecidableEq ι] {S : Type*} [CommRing S] (f : R →+* S)
    {s : Finset ι} {v : ι → R} (h : PairwiseUnitNodes s v) (i : ι) :
    (ringLagrangeBasis h i).map f = ringLagrangeBasis (h.map f) i := by
  by_cases hi : i ∈ s
  · rw [ringLagrangeBasis_of_mem h hi, ringLagrangeBasis_of_mem (h.map f) hi]
    rw [Polynomial.map_mul, map_C, map_lagrangeNum]
    congr 2
    apply ((h.map f).isUnit_denom hi).mul_left_cancel
    rw [IsUnit.mul_val_inv, ← map_lagrangeDenom, ← map_mul, IsUnit.mul_val_inv, map_one]
  · rw [ringLagrangeBasis_of_notMem h hi, ringLagrangeBasis_of_notMem (h.map f) hi,
      Polynomial.map_zero]

end NodalAndBasisDefs

section FieldBasisBridge

/-- Over any field `F`, `ringLagrangeBasis h i` (`i ∈ s`) coincides with `Lagrange.basis s v i`. -/
theorem ringLagrangeBasis_eq_lagrangeBasis {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v : ι → F} (h : PairwiseUnitNodes s v) {i : ι} (hi : i ∈ s) :
    ringLagrangeBasis h i = Lagrange.basis s v i := by
  rw [ringLagrangeBasis_of_mem h hi, Lagrange.basis]
  simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod, lagrangeNum]
  congr 2
  have h_inv_prod : (∏ x ∈ s.erase i, (v i - v x)⁻¹) = (lagrangeDenom s v i)⁻¹ := by
    rw [lagrangeDenom, Finset.prod_inv_distrib]
  rw [h_inv_prod]
  apply (h.isUnit_denom hi).mul_left_cancel
  rw [IsUnit.mul_val_inv, mul_inv_cancel₀ (h.isUnit_denom hi).ne_zero]

end FieldBasisBridge

/-! ### Root Factorization, Uniqueness, Interpolation, and Chinese Remainder Idempotents -/

section RootFactorizationAndUniqueness

variable {R : Type*} [CommRing R] {ι : Type*} {s : Finset ι} {v : ι → R}

/-- Over an arbitrary commutative ring `R`, any polynomial `P : R[X]` vanishing at every node of
a pairwise-unit family `(s, v)` is divisible by `nodalPoly s v` (no `IsDomain R` needed). -/
theorem nodalPoly_dvd_of_eval_eq_zero (h : PairwiseUnitNodes s v) {P : R[X]}
    (heval : ∀ i ∈ s, P.eval (v i) = 0) : nodalPoly s v ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [nodalPoly_empty]
      exact one_dvd P
  | @insert a t ha ih =>
      rcases (pairwiseUnitNodes_insert_iff ha).mp h with ⟨ht, hu⟩
      obtain ⟨Q, rfl⟩ := ih ht (fun i hi ↦ heval i (Finset.mem_insert_of_mem hi))
      have h_zero_a : (nodalPoly t v * Q).eval (v a) = 0 :=
        heval a (Finset.mem_insert_self a t)
      rw [eval_mul] at h_zero_a
      have hQ_root : IsRoot Q (v a) :=
        (isUnit_eval_nodalPoly_of_forall hu).mul_right_eq_zero.mp h_zero_a
      obtain ⟨Q', hQ'⟩ := dvd_iff_isRoot.mpr hQ_root
      refine ⟨Q', ?_⟩
      rw [hQ', nodalPoly_insert ha]
      ring

/-- Degree-`WithBot ℕ` uniqueness lemma over arbitrary commutative rings: if `P.degree < s.card`
and `P` vanishes at all nodes of a pairwise-unit family `(s, v)`, then `P = 0`. -/
theorem eq_zero_of_degree_lt_of_eval_eq_zero_of_pairwiseUnit (h : PairwiseUnitNodes s v)
    {P : R[X]} (heval : ∀ i ∈ s, P.eval (v i) = 0) (hdeg : P.degree < s.card) : P = 0 := by
  rcases subsingleton_or_nontrivial R with h_sub | h_nontriv
  · exact Subsingleton.elim P 0
  · obtain ⟨Q, hPQ⟩ := nodalPoly_dvd_of_eval_eq_zero h heval
    by_contra hP_ne
    have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hP_ne (by rw [hPQ, hQ0, mul_zero])
    have h_lc : (nodalPoly s v).leadingCoeff * Q.leadingCoeff ≠ 0 := by
      rw [(nodalPoly_monic s v).leadingCoeff, one_mul]
      exact leadingCoeff_ne_zero.mpr hQ_ne
    have h_deg_eq : P.degree = (nodalPoly s v).degree + Q.degree := by
      rw [hPQ, degree_mul' h_lc]
    rw [degree_nodalPoly, degree_eq_natDegree hQ_ne] at h_deg_eq
    have h_ge : (s.card : WithBot ℕ) ≤ P.degree := by
      rw [h_deg_eq, ← Nat.cast_add]
      exact WithBot.coe_le_coe.mpr (Nat.le_add_right s.card Q.natDegree)
    exact not_lt_of_ge h_ge hdeg

/-- `natDegree` uniqueness lemma over arbitrary commutative rings: if `PairwiseUnitNodes s v`,
`P` vanishes at all `v i` (`i ∈ s`), and `P.natDegree < s.card`, then `P = 0`. -/
theorem eq_zero_of_natDegree_lt_of_eval_eq_zero_of_pairwiseUnit (h : PairwiseUnitNodes s v)
    {P : R[X]} (heval : ∀ i ∈ s, P.eval (v i) = 0) (hdeg : P.natDegree < s.card) : P = 0 :=
  eq_zero_of_degree_lt_of_eval_eq_zero_of_pairwiseUnit h heval
    (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg))

/-- Two polynomials `P, Q : R[X]` of `natDegree < s.card` agreeing at all nodes of a
pairwise-unit family `(s, v)` over an arbitrary commutative ring `R` are equal. -/
theorem eq_of_natDegree_lt_of_eval_eq_of_pairwiseUnit (h : PairwiseUnitNodes s v) {P Q : R[X]}
    (hdegP : P.natDegree < s.card) (hdegQ : Q.natDegree < s.card)
    (heval : ∀ i ∈ s, P.eval (v i) = Q.eval (v i)) : P = Q := by
  rw [← sub_eq_zero]
  exact eq_zero_of_natDegree_lt_of_eval_eq_zero_of_pairwiseUnit h
    (fun i hi ↦ by rw [eval_sub, heval i hi, sub_self])
    (lt_of_le_of_lt (natDegree_sub_le P Q) (max_lt hdegP hdegQ))

end RootFactorizationAndUniqueness

section PolynomialIdentities

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → R}

/-- Kronecker delta diagonal evaluation: `(ringLagrangeBasis h i).eval (v i) = 1` for `i ∈ s`. -/
@[simp]
theorem eval_ringLagrangeBasis_self (h : PairwiseUnitNodes s v) {i : ι} (hi : i ∈ s) :
    (ringLagrangeBasis h i).eval (v i) = 1 := by
  rw [ringLagrangeBasis_of_mem h hi, eval_mul, eval_C, eval_lagrangeNum_self]
  exact IsUnit.val_inv_mul (h.isUnit_denom hi)

/-- Kronecker delta off-diagonal evaluation: `(ringLagrangeBasis h i).eval (v j) = 0` whenever
`i ≠ j` and `j ∈ s`. -/
theorem eval_ringLagrangeBasis_of_ne (h : PairwiseUnitNodes s v) {i j : ι} (hij : i ≠ j)
    (hj : j ∈ s) : (ringLagrangeBasis h i).eval (v j) = 0 := by
  by_cases hi : i ∈ s
  · rw [ringLagrangeBasis_of_mem h hi, eval_mul, eval_C, eval_lagrangeNum_of_ne hij hj, mul_zero]
  · rw [ringLagrangeBasis_of_notMem h hi, eval_zero]

/-- Combined Kronecker delta formula for `ringLagrangeBasis` at nodes `v j` (`j ∈ s`). -/
theorem eval_ringLagrangeBasis_at_node (h : PairwiseUnitNodes s v) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) :
    (ringLagrangeBasis h i).eval (v j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    exact eval_ringLagrangeBasis_self h hi
  · exact eval_ringLagrangeBasis_of_ne h hij hj

/-- Over any commutative ring `R`, `(ringLagrangeBasis h i).natDegree ≤ s.card - 1`. -/
theorem natDegree_ringLagrangeBasis_le (h : PairwiseUnitNodes s v) (i : ι) :
    (ringLagrangeBasis h i).natDegree ≤ s.card - 1 := by
  by_cases hi : i ∈ s
  · rw [ringLagrangeBasis_of_mem h hi]
    exact le_trans (natDegree_C_mul_le _ _) (natDegree_lagrangeNum_le hi)
  · rw [ringLagrangeBasis_of_notMem h hi, natDegree_zero]
    exact Nat.zero_le (s.card - 1)

/-- For nonempty `s`, every `ringLagrangeBasis h i` has `natDegree < s.card`. -/
theorem natDegree_ringLagrangeBasis_lt (h : PairwiseUnitNodes s v) (hs : s.Nonempty) (i : ι) :
    (ringLagrangeBasis h i).natDegree < s.card :=
  lt_of_le_of_lt (natDegree_ringLagrangeBasis_le h i) (Nat.sub_lt hs.card_pos Nat.zero_lt_one)

/-- Over any nontrivial commutative ring `R`, `(ringLagrangeBasis h i).natDegree = s.card - 1`
for every `i ∈ s`. -/
theorem natDegree_ringLagrangeBasis [Nontrivial R] (h : PairwiseUnitNodes s v)
    {i : ι} (hi : i ∈ s) : (ringLagrangeBasis h i).natDegree = s.card - 1 := by
  rw [ringLagrangeBasis_of_mem h hi]
  have h_lc : (C (↑(h.isUnit_denom hi).unit⁻¹ : R)).leadingCoeff *
      (lagrangeNum s v i).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_C, (lagrangeNum_monic s v i).leadingCoeff, mul_one]
    exact Units.ne_zero _
  rw [natDegree_mul' h_lc, natDegree_C, zero_add, natDegree_lagrangeNum hi]

/-- Partition of unity for ring-generic Lagrange basis polynomials: for nonempty `s`,
`∑ i ∈ s, ringLagrangeBasis h i = 1` in `R[X]`. -/
theorem sum_ringLagrangeBasis_eq_one (h : PairwiseUnitNodes s v) (hs : s.Nonempty) :
    ∑ i ∈ s, ringLagrangeBasis h i = 1 := by
  refine eq_of_natDegree_lt_of_eval_eq_of_pairwiseUnit h ?_ ?_ ?_
  · refine lt_of_le_of_lt (natDegree_sum_le s (fun i ↦ ringLagrangeBasis h i)) ?_
    rw [Finset.fold_max_lt]
    exact ⟨hs.card_pos, fun i _ ↦ natDegree_ringLagrangeBasis_lt h hs i⟩
  · rw [natDegree_one]
    exact hs.card_pos
  · intro j hj
    rw [eval_finsetSum, eval_one, ← Finset.add_sum_erase s _ hj,
      eval_ringLagrangeBasis_self h hj, add_eq_left]
    exact Finset.sum_eq_zero fun i hi ↦
      eval_ringLagrangeBasis_of_ne h (Finset.mem_erase.mp hi).1 hj

/-- Bundled `R`-linear Lagrange interpolation operator `(ι → R) →ₗ[R] R[X]` over an arbitrary
commutative ring `R` with pairwise-unit nodes. -/
noncomputable def ringInterpolate (h : PairwiseUnitNodes s v) : (ι → R) →ₗ[R] R[X] where
  toFun r := ∑ i ∈ s, C (r i) * ringLagrangeBasis h i
  map_add' r₁ r₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, map_add, add_mul]
  map_smul' c r := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, smul_eq_C_mul]

/-- Explicit sum formula for `ringInterpolate h r`. -/
@[simp]
theorem ringInterpolate_apply (h : PairwiseUnitNodes s v) (r : ι → R) :
    ringInterpolate h r = ∑ i ∈ s, C (r i) * ringLagrangeBasis h i := by
  rfl

/-- `ringInterpolate h r` evaluates to `r j` at every node `v j` (`j ∈ s`). -/
theorem eval_ringInterpolate_at_node (h : PairwiseUnitNodes s v) (r : ι → R)
    {j : ι} (hj : j ∈ s) : (ringInterpolate h r).eval (v j) = r j := by
  rw [ringInterpolate_apply, eval_finsetSum, ← Finset.add_sum_erase s _ hj]
  rw [eval_mul, eval_C, eval_ringLagrangeBasis_self h hj, mul_one, add_eq_left]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [eval_mul, eval_C, eval_ringLagrangeBasis_of_ne h (Finset.mem_erase.mp hi).1 hj, mul_zero]

/-- For nonempty `s`, `ringInterpolate h r` has `natDegree < s.card`. -/
theorem natDegree_ringInterpolate_lt (h : PairwiseUnitNodes s v) (hs : s.Nonempty)
    (r : ι → R) : (ringInterpolate h r).natDegree < s.card := by
  rw [ringInterpolate_apply]
  refine lt_of_le_of_lt (natDegree_sum_le s _) ?_
  rw [Finset.fold_max_lt]
  exact ⟨hs.card_pos, fun i _ ↦
    lt_of_le_of_lt (natDegree_C_mul_le _ _) (natDegree_ringLagrangeBasis_lt h hs i)⟩

/-- Ring-generic Lagrange polynomial interpolation: every `P : R[X]` with `P.natDegree < s.card`
equals `∑ i ∈ s, C (P.eval (v i)) * ringLagrangeBasis h i`. -/
theorem sum_C_mul_ringLagrangeBasis (h : PairwiseUnitNodes s v) {P : R[X]}
    (hdeg : P.natDegree < s.card) :
    ∑ i ∈ s, C (P.eval (v i)) * ringLagrangeBasis h i = P := by
  have hs : s.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hdeg)
  rw [← ringInterpolate_apply]
  exact eq_of_natDegree_lt_of_eval_eq_of_pairwiseUnit h
    (natDegree_ringInterpolate_lt h hs _) hdeg
    (fun j hj ↦ eval_ringInterpolate_at_node h (fun i ↦ P.eval (v i)) hj)

/-- Monomial interpolation identity: for `m < s.card`,
`∑ i ∈ s, C ((v i) ^ m) * ringLagrangeBasis h i = X ^ m`. -/
theorem sum_C_pow_mul_ringLagrangeBasis_eq_X_pow (h : PairwiseUnitNodes s v) {m : ℕ}
    (hm : m < s.card) : ∑ i ∈ s, C ((v i) ^ m) * ringLagrangeBasis h i = X ^ m := by
  have hdeg : (X ^ m : R[X]).natDegree < s.card := lt_of_le_of_lt (natDegree_X_pow_le m) hm
  simpa only [eval_pow, eval_X] using sum_C_mul_ringLagrangeBasis h hdeg

/-- Linear interpolation identity: when `1 < s.card`,
`∑ i ∈ s, C (v i) * ringLagrangeBasis h i = X`. -/
theorem sum_C_mul_ringLagrangeBasis_eq_X (h : PairwiseUnitNodes s v) (hc : 1 < s.card) :
    ∑ i ∈ s, C (v i) * ringLagrangeBasis h i = X := by
  simpa only [pow_one] using sum_C_pow_mul_ringLagrangeBasis_eq_X_pow h hc

/-- Uniqueness of expansion coefficients in the Lagrange basis: if
`∑ i ∈ s, C (r i) * ringLagrangeBasis h i = P`, then `r i = P.eval (v i)` for every `i ∈ s`. -/
theorem eq_eval_of_sum_C_mul_ringLagrangeBasis_eq (h : PairwiseUnitNodes s v) {r : ι → R}
    {P : R[X]} (h_eq : ∑ i ∈ s, C (r i) * ringLagrangeBasis h i = P) {i : ι} (hi : i ∈ s) :
    r i = P.eval (v i) := by
  rw [← h_eq, ← ringInterpolate_apply, eval_ringInterpolate_at_node h r hi]

/-- Eigenvalue factor identity: multiplying `ringLagrangeBasis h i` (`i ∈ s`) by `X - C (v i)`
yields `C (↑(h.isUnit_denom hi).unit⁻¹) * nodalPoly s v`. -/
theorem X_sub_C_mul_ringLagrangeBasis (h : PairwiseUnitNodes s v) {i : ι} (hi : i ∈ s) :
    (X - C (v i)) * ringLagrangeBasis h i =
      C (↑(h.isUnit_denom hi).unit⁻¹ : R) * nodalPoly s v := by
  rw [ringLagrangeBasis_of_mem h hi, ← mul_lagrangeNum_eq_nodalPoly hi]
  ring

/-- For every index `i : ι` (whether in `s` or not), `nodalPoly s v` divides
`(X - C (v i)) * ringLagrangeBasis h i`. -/
theorem nodalPoly_dvd_X_sub_C_mul_ringLagrangeBasis (h : PairwiseUnitNodes s v) (i : ι) :
    nodalPoly s v ∣ (X - C (v i)) * ringLagrangeBasis h i := by
  by_cases hi : i ∈ s
  · exact ⟨C (↑(h.isUnit_denom hi).unit⁻¹ : R),
      by rw [X_sub_C_mul_ringLagrangeBasis h hi, mul_comm]⟩
  · rw [ringLagrangeBasis_of_notMem h hi, mul_zero]
    exact dvd_zero (nodalPoly s v)

/-- Idempotence of `ringLagrangeBasis h i` modulo `nodalPoly s v`. -/
theorem nodalPoly_dvd_ringLagrangeBasis_sq_sub (h : PairwiseUnitNodes s v) (i : ι) :
    nodalPoly s v ∣ (ringLagrangeBasis h i * ringLagrangeBasis h i - ringLagrangeBasis h i) := by
  refine nodalPoly_dvd_of_eval_eq_zero h fun k hk ↦ ?_
  rw [eval_sub, eval_mul]
  by_cases hik : i = k
  · subst hik
    rw [eval_ringLagrangeBasis_self h hk, mul_one, sub_self]
  · rw [eval_ringLagrangeBasis_of_ne h hik hk, mul_zero, sub_self]

/-- Mutual orthogonality of distinct `ringLagrangeBasis` polynomials modulo `nodalPoly s v`. -/
theorem nodalPoly_dvd_ringLagrangeBasis_mul_of_ne (h : PairwiseUnitNodes s v) {i j : ι}
    (hij : i ≠ j) : nodalPoly s v ∣ (ringLagrangeBasis h i * ringLagrangeBasis h j) := by
  refine nodalPoly_dvd_of_eval_eq_zero h fun k hk ↦ ?_
  rw [eval_mul]
  by_cases hik : i = k
  · subst hik
    rw [eval_ringLagrangeBasis_of_ne h hij.symm hk, mul_zero]
  · rw [eval_ringLagrangeBasis_of_ne h hik hk, zero_mul]

/-- Remainder decomposition modulo `nodalPoly s v` for `P : R[X]` of arbitrary degree:
`nodalPoly s v` divides `P - ∑ i ∈ s, C (P.eval (v i)) * ringLagrangeBasis h i`. -/
theorem nodalPoly_dvd_sub_sum_C_eval_mul (h : PairwiseUnitNodes s v) (P : R[X]) :
    nodalPoly s v ∣ (P - ∑ i ∈ s, C (P.eval (v i)) * ringLagrangeBasis h i) := by
  refine nodalPoly_dvd_of_eval_eq_zero h fun k hk ↦ ?_
  rw [eval_sub, ← ringInterpolate_apply, eval_ringInterpolate_at_node h _ hk, sub_self]

end PolynomialIdentities

section ChineseRemainderQuotient

variable {R : Type*} [CommRing R] {ι : Type*}

/-- Evaluation `R`-algebra homomorphism `R[X] →ₐ[R] (s → R)` (`P ↦ fun i ↦ P.eval (v i)`). -/
noncomputable def evalNodesAlgHom (s : Finset ι) (v : ι → R) : R[X] →ₐ[R] (s → R) :=
  AlgHom.pi (fun i : s ↦ aeval (v i.1))

@[simp]
theorem evalNodesAlgHom_apply (s : Finset ι) (v : ι → R) (P : R[X]) (i : s) :
    evalNodesAlgHom s v P i = P.eval (v i.1) := by rfl

/-- `evalNodesAlgHom s v` vanishes on `Ideal.span {nodalPoly s v}`. -/
theorem evalNodesAlgHom_eq_zero_of_mem_span {s : Finset ι} {v : ι → R} {P : R[X]}
    (hP : P ∈ Ideal.span ({nodalPoly s v} : Set R[X])) : evalNodesAlgHom s v P = 0 := by
  obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
  ext i
  rw [map_mul, Pi.mul_apply, Pi.zero_apply, evalNodesAlgHom_apply, eval_nodalPoly_at_node i.2,
    zero_mul]

/-- Lifted `R`-algebra homomorphism `(R[X] ⧸ Ideal.span {nodalPoly s v}) →ₐ[R] (s → R)`. -/
noncomputable def quotientEvalNodesAlgHom (s : Finset ι) (v : ι → R) :
    (R[X] ⧸ Ideal.span ({nodalPoly s v} : Set R[X])) →ₐ[R] (s → R) :=
  Ideal.Quotient.liftₐ (Ideal.span ({nodalPoly s v} : Set R[X]))
    (evalNodesAlgHom s v) (fun _ hP ↦ evalNodesAlgHom_eq_zero_of_mem_span hP)

@[simp]
theorem quotientEvalNodesAlgHom_mk (s : Finset ι) (v : ι → R) (P : R[X]) (i : s) :
    quotientEvalNodesAlgHom s v (Ideal.Quotient.mk _ P) i = P.eval (v i.1) := by rfl

/-- Chinese Remainder `R`-algebra isomorphism `(R[X] ⧸ Ideal.span {nodalPoly s v}) ≃ₐ[R] (s → R)`
over an arbitrary commutative ring `R` for any pairwise-unit node family `(s, v)`. -/
noncomputable def quotientNodalPolyAlgEquivPi {s : Finset ι} {v : ι → R}
    (h : PairwiseUnitNodes s v) :
    (R[X] ⧸ Ideal.span ({nodalPoly s v} : Set R[X])) ≃ₐ[R] (s → R) :=
  AlgEquiv.ofBijective (quotientEvalNodesAlgHom s v)
    ⟨by
      intro x y hxy
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine nodalPoly_dvd_of_eval_eq_zero h fun i hi ↦ ?_
      have h_at := congr_fun hxy ⟨i, hi⟩
      rw [quotientEvalNodesAlgHom_mk, quotientEvalNodesAlgHom_mk] at h_at
      rw [eval_sub, h_at, sub_self],
     by
      classical
      intro f
      refine ⟨Ideal.Quotient.mk _
        (ringInterpolate h (fun i ↦ if hi : i ∈ s then f ⟨i, hi⟩ else 0)), ?_⟩
      ext ⟨j, hj⟩
      rw [quotientEvalNodesAlgHom_mk, eval_ringInterpolate_at_node h _ hj, dite_eq_left hj]⟩

@[simp]
theorem quotientNodalPolyAlgEquivPi_mk {s : Finset ι} {v : ι → R}
    (h : PairwiseUnitNodes s v) (P : R[X]) (i : s) :
    quotientNodalPolyAlgEquivPi h (Ideal.Quotient.mk _ P) i = P.eval (v i.1) := by rfl

end ChineseRemainderQuotient

/-! ### Endomorphism Projection Calculus and Internal Eigenspace Direct Sums -/

section EndomorphismHelpers

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*}

/-- Action of a polynomial `aeval T P` on an eigenvector `x : M` satisfying `T x = c • x`:
`(aeval T P) x = (P.eval c) • x` over any commutative ring `R`. -/
theorem aeval_apply_of_apply_eq_smul (T : M →ₗ[R] M) {c : R} {x : M}
    (hx : T x = c • x) (P : R[X]) : (aeval T P) x = (P.eval c) • x := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [map_add, LinearMap.add_apply, ihp, ihq, eval_add, add_smul]
  | monomial n a =>
      have h_pow : ∀ k : ℕ, (T ^ k) x = (c ^ k) • x := by
        intro k
        induction k with
        | zero =>
            rw [pow_zero, pow_zero, one_apply_eq_self, one_smul]
        | succ k ihk =>
            rw [pow_succ', mul_apply_eq_comp, ihk, map_smul, hx, smul_smul, ← pow_succ]
      rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
        h_pow n, LinearMap.smul_apply, one_apply_eq_self, smul_smul]

/-- If `nodalPoly s v ∣ P` and `aeval T (nodalPoly s v) = 0`, then `aeval T P = 0`. -/
theorem aeval_eq_zero_of_nodalPoly_dvd {s : Finset ι} {v : ι → R} {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) {P : R[X]} (hdvd : nodalPoly s v ∣ P) :
    aeval T P = 0 := by
  obtain ⟨Q, rfl⟩ := hdvd
  rw [map_mul, hT, zero_mul]

/-- Membership of `x : M` in `LinearMap.ker (T - c • LinearMap.id)` is `T x = c • x`. -/
theorem mem_ker_sub_smul_id_iff (T : M →ₗ[R] M) (c : R) (x : M) :
    x ∈ LinearMap.ker (T - c • LinearMap.id) ↔ T x = c • x := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero]

end EndomorphismHelpers

section EndomorphismProjectors

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → R}

/-- Lagrange eigenspace projector `aeval T (ringLagrangeBasis h i)` on an `R`-module `M`. -/
noncomputable def endProjector (h : PairwiseUnitNodes s v) (T : M →ₗ[R] M) (i : ι) : M →ₗ[R] M :=
  aeval T (ringLagrangeBasis h i)

/-- Unfolding identity `endProjector h T i = aeval T (ringLagrangeBasis h i)`. -/
theorem endProjector_eq_aeval (h : PairwiseUnitNodes s v) (T : M →ₗ[R] M) (i : ι) :
    endProjector h T i = aeval T (ringLagrangeBasis h i) := by rfl

@[simp]
theorem endProjector_of_notMem (h : PairwiseUnitNodes s v) (T : M →ₗ[R] M)
    {i : ι} (hi : i ∉ s) : endProjector h T i = 0 := by
  rw [endProjector_eq_aeval, ringLagrangeBasis_of_notMem h hi, map_zero]

/-- Any `R`-linear endomorphism `S` commuting with `T` commutes with `endProjector h T i`. -/
theorem commute_endProjector_of_commute (h : PairwiseUnitNodes s v) {S T : M →ₗ[R] M}
    (hST : Commute S T) (i : ι) : Commute S (endProjector h T i) := by
  rw [endProjector_eq_aeval]
  induction (ringLagrangeBasis h i) using Polynomial.induction_on' with
  | add p q ihp ihq => exact (map_add (aeval T) p q) ▸ ihp.add_right ihq
  | monomial n a =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_right a S).mul_right (hST.pow_right n)

/-- `T` commutes with each of its Lagrange projectors `endProjector h T i`. -/
theorem commute_endProjector (h : PairwiseUnitNodes s v) (T : M →ₗ[R] M) (i : ι) :
    Commute T (endProjector h T i) := commute_endProjector_of_commute h (Commute.refl T) i

/-- Eigenvector fixation: if `i ∈ s` and `T x = v i • x`, then `endProjector h T i x = x`. -/
theorem endProjector_apply_of_eigenvec_self (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    {i : ι} (hi : i ∈ s) {x : M} (hx : T x = v i • x) : endProjector h T i x = x := by
  rw [endProjector_eq_aeval, aeval_apply_of_apply_eq_smul T hx, eval_ringLagrangeBasis_self h hi,
    one_smul]

/-- Eigenvector annihilation: if `j ∈ s`, `i ≠ j`, and `T x = v j • x`, `endProjector h T i x = 0`.
-/
theorem endProjector_apply_of_eigenvec_of_ne (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    {i j : ι} (hij : i ≠ j) (hj : j ∈ s) {x : M} (hx : T x = v j • x) :
    endProjector h T i x = 0 := by
  rw [endProjector_eq_aeval, aeval_apply_of_apply_eq_smul T hx,
    eval_ringLagrangeBasis_of_ne h hij hj, zero_smul]

/-- Partition of unity: whenever `s.Nonempty`, `∑ i ∈ s, endProjector h T i = LinearMap.id`. -/
theorem sum_endProjector_eq_id (h : PairwiseUnitNodes s v) (T : M →ₗ[R] M) (hs : s.Nonempty) :
    ∑ i ∈ s, endProjector h T i = LinearMap.id := by
  have h_sum : ∑ i ∈ s, endProjector h T i = aeval T (∑ i ∈ s, ringLagrangeBasis h i) :=
    (map_sum (aeval T) _ s).symm
  rw [h_sum, sum_ringLagrangeBasis_eq_one h hs, map_one]
  rfl

/-- Spectral functional calculus for `T` annihilated by `nodalPoly s v`:
`aeval T P = ∑ i ∈ s, (P.eval (v i)) • endProjector h T i`. -/
theorem aeval_eq_sum_eval_smul_endProjector (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) (P : R[X]) :
    aeval T P = ∑ i ∈ s, (P.eval (v i)) • endProjector h T i := by
  have h_sub := aeval_eq_zero_of_nodalPoly_dvd hT (nodalPoly_dvd_sub_sum_C_eval_mul h P)
  rw [map_sub, sub_eq_zero] at h_sub
  rw [h_sub, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_eq_C_mul, map_smul, endProjector_eq_aeval]

/-- Partition of unity under `aeval T (nodalPoly s v) = 0` (valid even when `s = ∅`). -/
theorem sum_endProjector_eq_id_of_aeval_eq_zero (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) : ∑ i ∈ s, endProjector h T i = LinearMap.id := by
  have h1 := aeval_eq_sum_eval_smul_endProjector h hT 1
  simp only [map_one, eval_one, one_smul] at h1
  exact h1.symm

/-- Pointwise decomposition `x = ∑ i ∈ s, endProjector h T i x` under `aeval T (nodalPoly s v) = 0`.
-/
theorem sum_endProjector_apply (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) (x : M) : ∑ i ∈ s, endProjector h T i x = x := by
  simpa only [LinearMap.sum_apply, LinearMap.id_apply] using
    DFunLike.congr_fun (sum_endProjector_eq_id_of_aeval_eq_zero h hT) x

/-- Spectral power expansion: `∑ i ∈ s, (v i ^ m) • endProjector h T i = T ^ m`. -/
theorem sum_pow_smul_endProjector_eq_pow (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) (m : ℕ) :
    ∑ i ∈ s, (v i ^ m) • endProjector h T i = T ^ m := by
  simpa only [map_pow, aeval_X, eval_pow, eval_X] using
    (aeval_eq_sum_eval_smul_endProjector h hT (X ^ m)).symm

/-- Spectral decomposition of `T`: `∑ i ∈ s, v i • endProjector h T i = T`. -/
theorem sum_smul_endProjector_eq_self (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) : ∑ i ∈ s, v i • endProjector h T i = T := by
  simpa only [pow_one] using sum_pow_smul_endProjector_eq_pow h hT 1

/-- Idempotence `(endProjector h T i).comp (endProjector h T i) = endProjector h T i`. -/
theorem endProjector_comp_self (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) (i : ι) :
    (endProjector h T i).comp (endProjector h T i) = endProjector h T i := by
  have h_zero := aeval_eq_zero_of_nodalPoly_dvd hT (nodalPoly_dvd_ringLagrangeBasis_sq_sub h i)
  rwa [map_sub, map_mul, sub_eq_zero] at h_zero

/-- Pointwise idempotence `endProjector h T i (endProjector h T i x) = endProjector h T i x`. -/
theorem endProjector_idem_apply (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) (i : ι) (x : M) :
    endProjector h T i (endProjector h T i x) = endProjector h T i x :=
  DFunLike.congr_fun (endProjector_comp_self h hT i) x

/-- Mutual orthogonality: for `i ≠ j`, `(endProjector h T i).comp (endProjector h T j) = 0`. -/
theorem endProjector_comp_of_ne (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) {i j : ι} (hij : i ≠ j) :
    (endProjector h T i).comp (endProjector h T j) = 0 := by
  have h_zero := aeval_eq_zero_of_nodalPoly_dvd hT
    (nodalPoly_dvd_ringLagrangeBasis_mul_of_ne h hij)
  rwa [map_mul] at h_zero

/-- Pointwise orthogonality: for `i ≠ j`, `endProjector h T i (endProjector h T j x) = 0`. -/
theorem endProjector_apply_of_ne (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) {i j : ι} (hij : i ≠ j) (x : M) :
    endProjector h T i (endProjector h T j x) = 0 :=
  DFunLike.congr_fun (endProjector_comp_of_ne h hT hij) x

/-- Annihilation of `endProjector h T i` by `T - v i • LinearMap.id`. -/
theorem sub_smul_id_comp_endProjector (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) (i : ι) :
    (T - v i • LinearMap.id).comp (endProjector h T i) = 0 := by
  have h_zero := aeval_eq_zero_of_nodalPoly_dvd hT
    (nodalPoly_dvd_X_sub_C_mul_ringLagrangeBasis h i)
  have h_factor : aeval T (X - C (v i)) = T - v i • LinearMap.id := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    rfl
  rwa [map_mul, h_factor] at h_zero

/-- Eigenvalue action: `T (endProjector h T i x) = v i • endProjector h T i x`. -/
theorem apply_endProjector_eigenvalue (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) (i : ι) (x : M) :
    T (endProjector h T i x) = v i • endProjector h T i x := by
  have h_comp := DFunLike.congr_fun (sub_smul_id_comp_endProjector h hT i) x
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.zero_apply, sub_eq_zero] using h_comp

/-- Exact equality `LinearMap.range (endProjector h T i) = LinearMap.ker (T - v i • LinearMap.id)`.
-/
theorem range_endProjector_eq_ker (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) {i : ι} (hi : i ∈ s) :
    LinearMap.range (endProjector h T i) = LinearMap.ker (T - v i • LinearMap.id) := by
  ext y
  rw [LinearMap.mem_range, mem_ker_sub_smul_id_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ apply_endProjector_eigenvalue h hT i x,
    fun hy ↦ ⟨y, endProjector_apply_of_eigenvec_self h hi hy⟩⟩

/-- Canonical `R`-linear projection onto `LinearMap.ker (T - v i • LinearMap.id)`. -/
noncomputable def eigenspaceProjection (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) (i : ι) :
    M →ₗ[R] LinearMap.ker (T - v i • LinearMap.id) where
  toFun x := ⟨endProjector h T i x,
    (mem_ker_sub_smul_id_iff T (v i) _).mpr (apply_endProjector_eigenvalue h hT i x)⟩
  map_add' x y := Subtype.ext (map_add (endProjector h T i) x y)
  map_smul' c x := Subtype.ext (map_smul (endProjector h T i) c x)

@[simp]
theorem coe_eigenspaceProjection_apply (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) (i : ι) (x : M) :
    (eigenspaceProjection h hT i x : M) = endProjector h T i x := by rfl

/-- `eigenspaceProjection h hT i` (`i ∈ s`) is a left inverse to the submodule inclusion. -/
theorem eigenspaceProjection_comp_subtype (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) {i : ι} (hi : i ∈ s) :
    (eigenspaceProjection h hT i).comp (LinearMap.ker (T - v i • LinearMap.id)).subtype =
      LinearMap.id := by
  ext ⟨x, hx⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, coe_eigenspaceProjection_apply,
    LinearMap.id_apply]
  exact endProjector_apply_of_eigenvec_self h hi ((mem_ker_sub_smul_id_iff T (v i) x).mp hx)

/-- Internal direct-sum `R`-linear equivalence
`M ≃ₗ[R] ∀ i : s, LinearMap.ker (T - v i • LinearMap.id)` under `aeval T (nodalPoly s v) = 0`. -/
noncomputable def moduleEquivPiEigenspace (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) :
    M ≃ₗ[R] ∀ i : s, LinearMap.ker (T - v (i : ι) • LinearMap.id) where
  toFun x i := eigenspaceProjection h hT (i : ι) x
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, map_add, Submodule.coe_add]
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Submodule.coe_smul]
  invFun f := ∑ i : s, (f i : M)
  left_inv x := by
    change ∑ i : s, endProjector h T (i : ι) x = x
    rw [Finset.univ_eq_attach, Finset.sum_attach s (fun i ↦ endProjector h T i x)]
    exact sum_endProjector_apply h hT x
  right_inv f := by
    ext ⟨i, hi⟩
    change endProjector h T i (∑ j : s, (f j : M)) = (f ⟨i, hi⟩ : M)
    rw [map_sum, Finset.univ_eq_attach,
      ← Finset.add_sum_erase s.attach _ (Finset.mem_attach s ⟨i, hi⟩)]
    have hi_fix : endProjector h T i (f ⟨i, hi⟩ : M) = (f ⟨i, hi⟩ : M) :=
      endProjector_apply_of_eigenvec_self h hi
        ((mem_ker_sub_smul_id_iff T (v i) _).mp (f ⟨i, hi⟩).2)
    rw [hi_fix, add_eq_left]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij_val : i ≠ j.1 := fun h_eq ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h_eq.symm)
    exact endProjector_apply_of_eigenvec_of_ne h hij_val j.2
      ((mem_ker_sub_smul_id_iff T (v j.1) _).mp (f j).2)

@[simp]
theorem coe_moduleEquivPiEigenspace_apply (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) (x : M) (i : s) :
    (moduleEquivPiEigenspace h hT x i : M) = endProjector h T (i : ι) x := by rfl

@[simp]
theorem moduleEquivPiEigenspace_symm_apply (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0)
    (f : ∀ i : s, LinearMap.ker (T - v (i : ι) • LinearMap.id)) :
    (moduleEquivPiEigenspace h hT).symm f = ∑ i : s, (f i : M) := by rfl

end EndomorphismProjectors

section ProjectiveEigenspaces

/-- Every eigenspace `LinearMap.ker (T - v i • LinearMap.id)` (`i ∈ s`) of an endomorphism `T`
annihilated by `nodalPoly s v` on a projective `R`-module `M` is itself a projective `R`-module. -/
theorem eigenspace_projective {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Projective R M] {ι : Type*} {s : Finset ι} {v : ι → R}
    (h : PairwiseUnitNodes s v) {T : M →ₗ[R] M}
    (hT : aeval T (nodalPoly s v) = 0) {i : ι} (hi : i ∈ s) :
    Module.Projective R (LinearMap.ker (T - v i • LinearMap.id)) := by
  classical
  exact Module.Projective.of_split
    (LinearMap.ker (T - v i • LinearMap.id)).subtype
    (eigenspaceProjection h hT i)
    (eigenspaceProjection_comp_subtype h hT hi)

end ProjectiveEigenspaces

/-! ### Adams Weight Power Nodes and Consecutive Integer Multipliers -/

section AdamsPowerAndConsecutiveNodes

/-- Adams weight power node map `j ↦ (k : R) ^ j` associated to an Adams multiplier `k : ℕ`. -/
def adamsPowerNode (R : Type*) [CommRing R] (k : ℕ) (j : ℕ) : R := (k : R) ^ j

/-- Evaluation of `adamsPowerNode R k` at weight `j`. -/
@[simp]
theorem adamsPowerNode_apply (R : Type*) [CommRing R] (k j : ℕ) :
    adamsPowerNode R k j = (k : R) ^ j := by rfl

/-- Difference factorization `(k : R) ^ i - (k : R) ^ j = (k : R) ^ j * ((k : R) ^ (i - j) - 1)`
whenever `j ≤ i`. -/
theorem adamsPowerNode_sub_of_le (R : Type*) [CommRing R] (k : ℕ) {i j : ℕ} (hji : j ≤ i) :
    adamsPowerNode R k i - adamsPowerNode R k j = (k : R) ^ j * ((k : R) ^ (i - j) - 1) := by
  simp only [adamsPowerNode_apply]
  rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hji]

/-- Exact characterization of `PairwiseUnitNodes` for Adams weight power nodes `j ↦ (k : R) ^ j`
on `W : Finset ℕ`: for all `j < i` in `W`, `(k : R) ^ j` and `(k : R) ^ (i - j) - 1` are units. -/
theorem pairwiseUnitNodes_adamsPowerNode_iff_lt {R : Type*} [CommRing R] (W : Finset ℕ) (k : ℕ) :
    PairwiseUnitNodes W (adamsPowerNode R k) ↔
      ∀ i ∈ W, ∀ j ∈ W, j < i → IsUnit ((k : R) ^ j) ∧ IsUnit ((k : R) ^ (i - j) - 1) := by
  constructor
  · intro h i hi j hj hji
    have hu := h i hi j hj (ne_of_gt hji)
    rwa [adamsPowerNode_sub_of_le R k (le_of_lt hji), IsUnit.mul_iff] at hu
  · intro h i hi j hj hij
    rcases lt_trichotomy j i with hji | rfl | hij_lt
    · rw [adamsPowerNode_sub_of_le R k (le_of_lt hji), IsUnit.mul_iff]
      exact h i hi j hj hji
    · exact False.elim (hij rfl)
    · have h_neg : adamsPowerNode R k i - adamsPowerNode R k j =
          -(adamsPowerNode R k j - adamsPowerNode R k i) := by ring
      rw [h_neg]
      exact ((adamsPowerNode_sub_of_le R k (le_of_lt hij_lt)) ▸
        IsUnit.mul_iff.mpr (h j hj i hi hij_lt)).neg

/-- Sufficient condition for `PairwiseUnitNodes W (adamsPowerNode R k)` from unit `k` and unit
cyclotomic differences `(k : R) ^ (i - j) - 1`. -/
theorem pairwiseUnitNodes_adamsPowerNode_of_isUnit {R : Type*} [CommRing R] (W : Finset ℕ)
    {k : ℕ} (hk : IsUnit (k : R))
    (hcyc : ∀ i ∈ W, ∀ j ∈ W, j < i → IsUnit ((k : R) ^ (i - j) - 1)) :
    PairwiseUnitNodes W (adamsPowerNode R k) := by
  rw [pairwiseUnitNodes_adamsPowerNode_iff_lt]
  exact fun i hi j hj hji ↦ ⟨hk.pow j, hcyc i hi j hj hji⟩

/-- Specialized Adams weight nodal polynomial `∏ j ∈ W, (X - C ((k : R) ^ j))`. -/
noncomputable def adamsNodalPoly (R : Type*) [CommRing R] (W : Finset ℕ) (k : ℕ) : R[X] :=
  nodalPoly W (adamsPowerNode R k)

/-- Specialized Adams weight Lagrange basis polynomial for weight `j` in `W`. -/
noncomputable def adamsLagrangeBasis {R : Type*} [CommRing R] {W : Finset ℕ} {k : ℕ}
    (h : PairwiseUnitNodes W (adamsPowerNode R k)) (j : ℕ) : R[X] := ringLagrangeBasis h j

/-- Specialized Adams weight projector `aeval ψk (adamsLagrangeBasis h j)` on `M`. -/
noncomputable def adamsWeightProjector {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {W : Finset ℕ} {k : ℕ}
    (h : PairwiseUnitNodes W (adamsPowerNode R k)) (ψk : M →ₗ[R] M) (j : ℕ) : M →ₗ[R] M :=
  endProjector h ψk j

/-- Direct-sum decomposition of `M` into its Adams weight eigenspaces (`j ∈ W`). -/
noncomputable def adamsWeightEigenspaceEquiv {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {W : Finset ℕ} {k : ℕ}
    (h : PairwiseUnitNodes W (adamsPowerNode R k)) {ψk : M →ₗ[R] M}
    (hψ : aeval ψk (adamsNodalPoly R W k) = 0) :
    M ≃ₗ[R] ∀ j : W, LinearMap.ker (ψk - ((k : R) ^ (j : ℕ)) • LinearMap.id) :=
  moduleEquivPiEigenspace h hψ

/-- Natural-number cast node map `m ↦ (m : R)` used for consecutive Adams multipliers. -/
def natCastNode (R : Type*) [CommRing R] (m : ℕ) : R := (m : R)

/-- Evaluation of `natCastNode R` at `m`. -/
@[simp]
theorem natCastNode_apply (R : Type*) [CommRing R] (m : ℕ) : natCastNode R m = (m : R) := by rfl

/-- Finset `Finset.Icc 1 (N + 1)` of consecutive integer multipliers `{1, 2, ..., N + 1}`. -/
def consecutiveNodes (N : ℕ) : Finset ℕ := Finset.Icc 1 (N + 1)

/-- `consecutiveNodes N` has cardinality `N + 1`. -/
@[simp]
theorem card_consecutiveNodes (N : ℕ) : (consecutiveNodes N).card = N + 1 := by
  rw [consecutiveNodes, Nat.card_Icc]
  omega

/-- `consecutiveNodes N` is nonempty for every `N : ℕ`. -/
theorem consecutiveNodes_nonempty (N : ℕ) : (consecutiveNodes N).Nonempty :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 N⟩⟩

/-- Product identity `∏ d ∈ Finset.Icc 1 N, (d : R) = (N.factorial : R)`. -/
private lemma prod_Icc_natCast_eq_factorial (R : Type*) [CommRing R] (N : ℕ) :
    (∏ d ∈ Finset.Icc 1 N, (d : R)) = (N.factorial : R) := by
  induction N with
  | zero =>
      have h_empty : Finset.Icc 1 0 = ∅ := rfl
      rw [h_empty, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one]
  | succ n ih =>
      have h_ins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h_notMem : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      rw [h_ins, Finset.prod_insert h_notMem, ih, Nat.factorial_succ, Nat.cast_mul]

/-- Exact characterization of `PairwiseUnitNodes` on `{1, 2, ..., N + 1}` over an arbitrary
commutative ring `R`: the pairwise differences are all units in `R` if and only if
`(N.factorial : R)` is a unit in `R` (matching `ℤ[1/N!]`). -/
theorem pairwiseUnitNodes_consecutiveNodes_iff {R : Type*} [CommRing R] (N : ℕ) :
    PairwiseUnitNodes (consecutiveNodes N) (natCastNode R) ↔ IsUnit (N.factorial : R) := by
  constructor
  · intro h
    rw [← prod_Icc_natCast_eq_factorial R N]
    refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have h_mem_d1 : d + 1 ∈ consecutiveNodes N := by
      rw [consecutiveNodes, Finset.mem_Icc]
      omega
    have h_mem_1 : 1 ∈ consecutiveNodes N := by
      rw [consecutiveNodes, Finset.mem_Icc]
      omega
    have hu := h (d + 1) h_mem_d1 1 h_mem_1 (by omega)
    simpa only [natCastNode_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hu
  · intro h_fac i hi j hj hij
    rw [consecutiveNodes, Finset.mem_Icc] at hi hj
    have h_unit_diff : ∀ a b : ℕ, b < a → a ≤ N + 1 → 1 ≤ b → IsUnit (((a - b : ℕ) : R)) := by
      intro a b hba ha hb
      obtain ⟨q, hq⟩ := Nat.dvd_factorial (by omega) (by omega : a - b ≤ N)
      exact isUnit_of_dvd_unit ⟨(q : R), by rw [hq, Nat.cast_mul]⟩ h_fac
    rcases lt_trichotomy j i with hji | rfl | hij_lt
    · simp only [natCastNode_apply, ← Nat.cast_sub (le_of_lt hji)]
      exact h_unit_diff i j hji hi.2 hj.1
    · exact False.elim (hij rfl)
    · have h_neg : (i : R) - (j : R) = -(((j - i : ℕ) : R)) := by
        rw [Nat.cast_sub (le_of_lt hij_lt)]
        ring
      simp only [natCastNode_apply, h_neg]
      exact (h_unit_diff j i hij_lt hj.2 hi.1).neg

/-- Over any commutative ring `R` in which `N!` is invertible (`IsUnit (N.factorial : R)`), every
polynomial `P : R[X]` of `natDegree ≤ N` is uniquely reconstructed from `P(1), ..., P(N + 1)`. -/
theorem sum_C_eval_consecutiveNodes_eq {R : Type*} [CommRing R] {N : ℕ}
    (hfac : IsUnit (N.factorial : R)) {P : R[X]} (hdeg : P.natDegree ≤ N) :
    ∑ m ∈ consecutiveNodes N,
      C (P.eval (m : R)) *
        ringLagrangeBasis ((pairwiseUnitNodes_consecutiveNodes_iff N).mpr hfac) m = P := by
  have hdeg_lt : P.natDegree < (consecutiveNodes N).card := by
    rw [card_consecutiveNodes]
    exact Nat.lt_succ_of_le hdeg
  exact sum_C_mul_ringLagrangeBasis ((pairwiseUnitNodes_consecutiveNodes_iff N).mpr hfac) hdeg_lt

end AdamsPowerAndConsecutiveNodes

/-! ### Concrete Witnesses and Hypothesis-Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- The weight-`{0, 1, 2}` finset used for concrete `k = 2` Adams power-node witnesses
`{1, 2, 4}`. -/
def weightThreeSet : Finset ℕ :=
  {0, 1, 2}

/-- `weightThreeSet` has cardinality `3`. -/
@[simp]
theorem card_weightThreeSet : weightThreeSet.card = 3 := by
  decide

/-- Over any commutative ring `R` in which `2` and `3` are units, the `k = 2` Adams power nodes
`{1, 2, 4}` on `weightThreeSet = {0, 1, 2}` satisfy `PairwiseUnitNodes`. -/
private lemma pairwiseUnitNodes_weightThreeSet_of_isUnit_two_three {R : Type*} [CommRing R]
    (hu2 : IsUnit (2 : R)) (hu3 : IsUnit (3 : R)) :
    PairwiseUnitNodes weightThreeSet (adamsPowerNode R 2) := by
  have h_sub1 : ((2 : ℕ) : R) - 1 = 1 := by norm_num
  have h_pow2 : ((2 : ℕ) : R) ^ 2 - 1 = 3 := by norm_num
  have h_cast2 : ((2 : ℕ) : R) = 2 := Nat.cast_two
  rw [pairwiseUnitNodes_adamsPowerNode_iff_lt]
  intro i hi j hj hji
  simp only [weightThreeSet, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl
  · omega
  · rcases hj with rfl | rfl | rfl
    · rw [pow_zero, Nat.sub_zero, pow_one, h_sub1]
      exact ⟨isUnit_one, isUnit_one⟩
    · omega
    · omega
  · rcases hj with rfl | rfl | rfl
    · rw [pow_zero, Nat.sub_zero, h_pow2]
      exact ⟨isUnit_one, hu3⟩
    · change IsUnit (((2 : ℕ) : R) ^ 1) ∧ IsUnit (((2 : ℕ) : R) ^ 1 - 1)
      rw [pow_one, h_sub1, h_cast2]
      exact ⟨hu2, isUnit_one⟩
    · omega

/-- Concrete rational witness (`R = ℚ`, `k = 2`, weights `{0, 1, 2}`, nodes `{1, 2, 4}`):
`PairwiseUnitNodes` holds over `ℚ`. -/
theorem pairwiseUnitNodes_rat_two :
    PairwiseUnitNodes weightThreeSet (adamsPowerNode ℚ 2) :=
  pairwiseUnitNodes_weightThreeSet_of_isUnit_two_three (by norm_num) (by norm_num)

/-- Explicit polynomial decomposition `X = 1 * e₀ + 2 * e₁ + 4 * e₂` in `ℚ[X]` for the `k = 2`
Adams Lagrange idempotents on `{0, 1, 2}`. -/
theorem rat_two_adams_X_decomposition :
    ringLagrangeBasis pairwiseUnitNodes_rat_two 0 +
      C (2 : ℚ) * ringLagrangeBasis pairwiseUnitNodes_rat_two 1 +
      C (4 : ℚ) * ringLagrangeBasis pairwiseUnitNodes_rat_two 2 = (X : ℚ[X]) := by
  have hc : 1 < weightThreeSet.card := by decide
  have h_sum := sum_C_mul_ringLagrangeBasis_eq_X pairwiseUnitNodes_rat_two hc
  have h_expand :
      (∑ i ∈ weightThreeSet,
        C (adamsPowerNode ℚ 2 i) * ringLagrangeBasis pairwiseUnitNodes_rat_two i) =
      C (adamsPowerNode ℚ 2 0) * ringLagrangeBasis pairwiseUnitNodes_rat_two 0 +
        (C (adamsPowerNode ℚ 2 1) * ringLagrangeBasis pairwiseUnitNodes_rat_two 1 +
          C (adamsPowerNode ℚ 2 2) * ringLagrangeBasis pairwiseUnitNodes_rat_two 2) := by
    simp only [weightThreeSet]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [h_expand] at h_sum
  simp only [adamsPowerNode_apply] at h_sum
  norm_num at h_sum
  rw [← h_sum]
  ring

/-- Concrete modular witness over `ZMod 5` (`R = ℤ/5ℤ`, `k = 2`, weights `{0, 1, 2}`, nodes
`{1, 2, 4}`): `2` has multiplicative order `4 > 2` in `(ZMod 5)ˣ`, so `PairwiseUnitNodes` holds. -/
theorem pairwiseUnitNodes_zmod5_two :
    PairwiseUnitNodes weightThreeSet (adamsPowerNode (ZMod 5) 2) :=
  pairwiseUnitNodes_weightThreeSet_of_isUnit_two_three
    ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
    ⟨⟨3, 2, by decide, by decide⟩, rfl⟩

/-- Partition of unity for the `k = 2` Adams Lagrange basis over `ZMod 5` on `{0, 1, 2}`. -/
theorem zmod5_two_sum_lagrangeBasis_eq_one :
    ∑ j ∈ weightThreeSet, ringLagrangeBasis pairwiseUnitNodes_zmod5_two j =
      (1 : (ZMod 5)[X]) :=
  sum_ringLagrangeBasis_eq_one pairwiseUnitNodes_zmod5_two ⟨0, by decide⟩

/-- Concrete zero-divisor modular witness over `ZMod 25` (`R = ℤ/5²ℤ`, where `5 ≠ 0` and
`5 * 5 = 0`): the `k = 2` power nodes `{1, 2, 4}` still satisfy `PairwiseUnitNodes`. -/
theorem zmod25_has_zero_divisors_and_pairwiseUnitNodes :
    ((5 : ZMod 25) ≠ 0 ∧ (5 : ZMod 25) * 5 = 0) ∧
      PairwiseUnitNodes weightThreeSet (adamsPowerNode (ZMod 25) 2) :=
  ⟨⟨by decide, by decide⟩,
    pairwiseUnitNodes_weightThreeSet_of_isUnit_two_three
      ⟨⟨2, 13, by decide, by decide⟩, rfl⟩
      ⟨⟨3, 17, by decide, by decide⟩, rfl⟩⟩

/-- Helper lemma: a two-value map `fun i : Fin 2 ↦ if i = 0 then a else b` is injective on
`Finset.univ` whenever `a ≠ b`. -/
private lemma injOn_finTwo_ite {α : Type*} {a b : α} (hab : a ≠ b) :
    Set.InjOn (fun i : Fin 2 ↦ if i = 0 then a else b) (Finset.univ : Finset (Fin 2)) := by
  intro i _ j _ hij
  fin_cases i
  · fin_cases j
    · rfl
    · exact False.elim (hab hij)
  · fin_cases j
    · exact False.elim (hab hij.symm)
    · rfl

/-- Distinct nodes `0` and `3` in `ZMod 6`, whose difference `3 - 0 = 3` is a zero divisor rather
than a unit in `ZMod 6`. -/
def zmod6BadNodes (i : Fin 2) : ZMod 6 :=
  if i = 0 then 0 else 3

/-- The nonzero linear polynomial `2 X ∈ (ZMod 6)[X]` used in the sharpness counterexample. -/
noncomputable def zmod6ZeroDivPoly : (ZMod 6)[X] :=
  C (2 : ZMod 6) * X

/-- Sharpness counterexample 1 (`ZMod 6`): `zmod6BadNodes` is injective on `Finset.univ`, yet
`PairwiseUnitNodes` fails because `3 ∉ (ZMod 6)ˣ`, and the nonzero degree-`1` polynomial `2 X`
(`natDegree < 2`) vanishes at both `0` and `3`! Thus `Set.InjOn` cannot replace
`PairwiseUnitNodes` in `eq_zero_of_natDegree_lt_of_eval_eq_zero_of_pairwiseUnit`. -/
theorem zmod6_sharpness_counterexample :
    Set.InjOn zmod6BadNodes (Finset.univ : Finset (Fin 2)) ∧
      ¬ PairwiseUnitNodes (Finset.univ : Finset (Fin 2)) zmod6BadNodes ∧
      zmod6ZeroDivPoly ≠ 0 ∧
      zmod6ZeroDivPoly.natDegree < (Finset.univ : Finset (Fin 2)).card ∧
      ∀ i ∈ (Finset.univ : Finset (Fin 2)), zmod6ZeroDivPoly.eval (zmod6BadNodes i) = 0 := by
  refine ⟨injOn_finTwo_ite (by decide), ?_, ?_, ?_, ?_⟩
  · intro h_unit
    have hu := h_unit 1 (Finset.mem_univ 1) 0 (Finset.mem_univ 0) (by decide)
    rcases hu with ⟨⟨u, v, huv, _⟩, hu_eq⟩
    revert huv hu_eq
    revert u v
    decide
  · intro h_zero
    have h_c1 : zmod6ZeroDivPoly.coeff 1 = 0 := by rw [h_zero, coeff_zero]
    rw [zmod6ZeroDivPoly, coeff_C_mul, coeff_X_one, mul_one] at h_c1
    revert h_c1
    decide
  · rw [Finset.card_univ, Fintype.card_fin]
    have h_le : zmod6ZeroDivPoly.natDegree ≤ 1 := by
      rw [zmod6ZeroDivPoly]
      exact le_trans (natDegree_C_mul_le _ _) natDegree_X_le
    omega
  · intro i _
    rw [zmod6ZeroDivPoly, eval_mul, eval_C, eval_X]
    fin_cases i
    · decide
    · decide

/-- The parity sublattice `{(a, b) ∈ ℤ × ℤ | 2 ∣ (a - b)}` over the integral domain `ℤ`. -/
@[expose]
def ParityLattice : Submodule ℤ (ℤ × ℤ) where
  carrier := {p : ℤ × ℤ | ∃ k : ℤ, p.1 - p.2 = 2 * k}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    change (a₁ + a₂) - (b₁ + b₂) = 2 * (k₁ + k₂)
    calc
      (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) := by ring
      _ = 2 * k₁ + 2 * k₂ := by rw [hk₁, hk₂]
      _ = 2 * (k₁ + k₂) := by ring
  smul_mem' := by
    rintro c ⟨a, b⟩ ⟨k, hk⟩
    refine ⟨c * k, ?_⟩
    change c * a - c * b = 2 * (c * k)
    calc
      c * a - c * b = c * (a - b) := by ring
      _ = c * (2 * k) := by rw [hk]
      _ = 2 * (c * k) := by ring

/-- Membership in `ParityLattice` is equivalent to `∃ k : ℤ, p.1 - p.2 = 2 * k`. -/
theorem mem_parityLattice_iff {p : ℤ × ℤ} :
    p ∈ ParityLattice ↔ ∃ k : ℤ, p.1 - p.2 = 2 * k := by
  exact Iff.rfl

/-- The `ℤ`-linear endomorphism `(a, b) ↦ (0, 2 * b)` on `ParityLattice` (eigenvalues `0, 2`). -/
def parityEndo : ParityLattice →ₗ[ℤ] ParityLattice where
  toFun x := ⟨(0, 2 * x.1.2), ⟨-x.1.2, by ring⟩⟩
  map_add' x y := by
    ext
    · simp only [Submodule.coe_add, Prod.fst_add]
      ring
    · simp only [Submodule.coe_add, Prod.snd_add]
      ring
  map_smul' c x := by
    ext
    · simp only [RingHom.id_apply, Submodule.coe_smul, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [RingHom.id_apply, Submodule.coe_smul, Prod.smul_snd, smul_eq_mul]
      ring

/-- Coordinates of `parityEndo x` in `ℤ × ℤ`. -/
@[simp]
theorem coe_parityEndo_apply (x : ParityLattice) :
    (parityEndo x : ℤ × ℤ) = (0, 2 * x.1.2) := by
  rfl

/-- Distinct integer nodes `0` and `2` in `ℤ`, whose difference `2` is non-invertible in `ℤ`. -/
def intEvenNodes (i : Fin 2) : ℤ :=
  if i = 0 then 0 else 2

/-- Sharpness counterexample 2 (`ℤ` Parity Sublattice): even over the integral domain `ℤ`, for
distinct nodes `v 0 = 0, v 1 = 2` failing `PairwiseUnitNodes` (`2 ∉ ℤˣ`), `parityEndo` satisfies
`aeval parityEndo (nodalPoly univ intEvenNodes) = 0`, yet `ParityLattice` does NOT split as the
internal direct sum of its `0`- and `2`-eigenspaces because `(1, 1)` lies outside their sum. -/
theorem int_parityLattice_sharpness_counterexample :
    Set.InjOn intEvenNodes (Finset.univ : Finset (Fin 2)) ∧
      ¬ PairwiseUnitNodes (Finset.univ : Finset (Fin 2)) intEvenNodes ∧
      aeval parityEndo (nodalPoly (Finset.univ : Finset (Fin 2)) intEvenNodes) = 0 ∧
      (⟨(1, 1), ⟨0, by ring⟩⟩ : ParityLattice) ∉
        LinearMap.ker (parityEndo - intEvenNodes 0 • LinearMap.id) ⊔
          LinearMap.ker (parityEndo - intEvenNodes 1 • LinearMap.id) := by
  refine ⟨injOn_finTwo_ite (by decide), ?_, ?_, ?_⟩
  · intro h_unit
    have hu := h_unit 1 (Finset.mem_univ 1) 0 (Finset.mem_univ 0) (by decide)
    change IsUnit ((2 : ℤ) - 0) at hu
    rw [sub_zero, Int.isUnit_iff] at hu
    omega
  · have h_univ : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [h_univ, nodalPoly_insert (by decide), nodalPoly_singleton]
    have h0 : intEvenNodes 0 = 0 := rfl
    have h1 : intEvenNodes 1 = 2 := rfl
    rw [h0, h1, map_zero, sub_zero, map_mul, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one]
    ext ⟨⟨a, b⟩, hab⟩
    · simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, coe_parityEndo_apply, LinearMap.zero_apply,
        Submodule.coe_zero, Prod.fst_zero]
    · simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, coe_parityEndo_apply, Submodule.coe_sub, Submodule.coe_smul,
        Prod.snd_sub, Prod.smul_snd, smul_eq_mul, LinearMap.zero_apply,
        Submodule.coe_zero, Prod.snd_zero]
      ring
  · intro h_mem
    rcases Submodule.mem_sup.mp h_mem with ⟨u, hu, w, hw, huw⟩
    rw [mem_ker_sub_smul_id_iff] at hu hw
    have hu_snd : 2 * u.1.2 = 0 := by
      have h_eq := congr_arg (fun z : ParityLattice ↦ (z : ℤ × ℤ).2) hu
      simpa only [coe_parityEndo_apply, intEvenNodes, ↓reduceIte, zero_smul,
        Submodule.coe_zero, Prod.snd_zero] using h_eq
    have ub_zero : u.1.2 = 0 := by omega
    obtain ⟨ku, hku⟩ := u.2
    rw [ub_zero, sub_zero] at hku
    have hw_fst : 0 = 2 * w.1.1 := by
      have h_eq := congr_arg (fun z : ParityLattice ↦ (z : ℤ × ℤ).1) hw
      simpa only [coe_parityEndo_apply, intEvenNodes, one_ne_zero, ↓reduceIte,
        Submodule.coe_smul, Prod.smul_fst, smul_eq_mul] using h_eq
    have wa_zero : w.1.1 = 0 := by omega
    have h_sum_fst : u.1.1 + w.1.1 = 1 :=
      congr_arg (fun z : ParityLattice ↦ (z : ℤ × ℤ).1) huw
    omega

end WitnessesAndSharpness

end PaperLib.KTheory.AdamsProjector.LagrangeIdempotents
