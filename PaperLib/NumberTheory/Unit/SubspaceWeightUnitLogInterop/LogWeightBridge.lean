/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Volume
public import PaperLib.NumberTheory.NumberField.AdmissibleUnits

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.RealPlace
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Units

/-!
# Admissible Unit Log Lattice and Subspace Weight Bridge

Let $K$ be a number field and let $u : \iota \to \mathcal{O}_K^\times$ be a finite family of
units. Evaluating `Real.log (v (u i : K))` across all places
$v : \mathrm{AbsoluteValue}\,K\,\mathbb{R}$ defines the unit logarithmic exponent family
`unitLogExp u`. At every finite place $v$, $|u_i|_v = 1$, so `unitLogExp u v.1 i = 0`, while at
each infinite place $w$, multiplying by the local multiplicity `w.mult` recovers the archimedean
logarithmic embedding `NumberField.Units.fullLogMap`.

By the product formula (`NumberField.Units.sum_fullLogMap`), every unit logarithmic exponent family
lies in the trace-zero hyperplane for the Schmidt approximation weight
`TauCeti.NumberField.approxWeight`:
`approxWeight S₀ (unitLogExp u) = 0`, making `approxWeight`, `Q ^ approxWeight`, and the empty
volume-to-covolume ratio `volume_div_covolume_empty` invariant under shifting exponent families by
`unitLogExp u`.

For the absolute weight `TauCeti.NumberField.approxAbsWeight`, restricting to totally real-positive
units `NumberField.totallyPositiveIntegerUnits` decomposes `approxAbsWeight S₀ (unitLogExp u)` into
the real-place logarithmic projection `NumberField.Units.realLogProj` plus twice the complex-place
logarithms, dominating the real-place $\ell^1$-norm and coinciding with it when $K$ is totally real.
Combined with `NumberField.IsAdmissibleSubgroup`, this yields closed-ball finiteness for bounded
`approxAbsWeight`, bounded fundamental-domain translation representatives, and a sharp torsion
characterization (`approxAbsWeight S₀ (unitLogExp u) = 0 ↔ ∀ i, u i ∈ NumberField.Units.torsion K`).

## Main definitions

* `PaperLib.NumberTheory.RamifiedArtinUnitLogInterop.unitLogExp`: the logarithmic exponent family
  `(v, i) ↦ Real.log (v (u i : K))` attached to a family of integral units `u : ι → (𝓞 K)ˣ`.

## Main results

* `PaperLib.NumberTheory.RamifiedArtinUnitLogInterop.fullLogMap_approxWeight_hyperplaneZero`:
  trace-zero hyperplane orthogonality `approxWeight S₀ (unitLogExp u) = 0`.
* `PaperLib.NumberTheory.RamifiedArtinUnitLogInterop.rpow_approxWeight_add_unitLogExp` and
  `volume_div_covolume_empty_add_unitLogExp`: gauge invariance of `Q ^ approxWeight` and the
  empty volume-to-covolume ratio under shifting by `unitLogExp u`.
* `PaperLib.NumberTheory.RamifiedArtinUnitLogInterop.realLogProj_totallyPositive_approxAbsWeight`:
  real/complex signature decomposition and trace-zero identity for totally real-positive units.
* `finite_approxAbsWeight_le_of_isAdmissibleSubgroup`,
  `finite_approxAbsWeight_family_le_of_isAdmissibleSubgroup`, and
  `exists_add_realLogProj_mem_closedBall_and_approxWeight_zero`: closed-ball finiteness and
  uniform fundamental-domain representatives for admissible unit subgroups.
* `PaperLib.NumberTheory.RamifiedArtinUnitLogInterop.approxAbsWeight_unitLogExp_eq_zero_iff`:
  torsion characterization of vanishing absolute weight.

## References

* W. M. Schmidt, *Norm Form Equations*, Annals of Mathematics **96** (1972), no. 3, 526–551,
  DOI `10.2307/1970824`.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2001,
  DOI `10.1017/cbo9780511542879`.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer-Verlag, Berlin, 1999, DOI `10.1007/978-3-662-03983-0`.
* S. Lang, *Algebraic Number Theory*, Springer, New York, 1994,
  DOI `10.1007/978-1-4612-0853-2`.
* W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics **785**,
  Springer-Verlag, Berlin, 1980, DOI `10.1007/978-3-540-38645-2`.
* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Graduate Texts in
  Mathematics **201**, Springer-Verlag, New York, 2000, DOI `10.1007/978-1-4612-1210-2`.

All results in this module are proved under standard Lean axioms.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.Units Polynomial TauCeti.NumberField
open scoped NumberField

namespace PaperLib.NumberTheory.RamifiedArtinUnitLogInterop

/-- Classical `Fintype` instance on real infinite places scoped to
`PaperLib.NumberTheory.RamifiedArtinUnitLogInterop`. -/
noncomputable scoped instance instFintypeIsRealPlace
    {K : Type*} [Field K] [NumberField K] :
    Fintype { w : InfinitePlace K // w.IsReal } :=
  @Subtype.fintype _ _ (Classical.decPred _) inferInstance

/-- Classical `Fintype` instance on complex infinite places scoped to
`PaperLib.NumberTheory.RamifiedArtinUnitLogInterop`. -/
noncomputable scoped instance instFintypeIsComplexPlace
    {K : Type*} [Field K] [NumberField K] :
    Fintype { w : InfinitePlace K // w.IsComplex } :=
  @Subtype.fintype _ _ (Classical.decPred _) inferInstance

/-! ### Unit Logarithmic Exponent Family -/

section UnitLogExp

/-- The logarithmic exponent family `v i ↦ Real.log (v (u i : K))` induced by a family of
integral units `u : ι → (𝓞 K)ˣ`. -/
noncomputable def unitLogExp {K : Type*} [Field K] {ι : Type*} (u : ι → (𝓞 K)ˣ) :
    AbsoluteValue K ℝ → ι → ℝ :=
  fun v i ↦ Real.log (v (u i : K))

/-- Componentwise evaluation of `unitLogExp`. -/
theorem unitLogExp_apply {K : Type*} [Field K] {ι : Type*} (u : ι → (𝓞 K)ˣ)
    (v : AbsoluteValue K ℝ) (i : ι) :
    unitLogExp u v i = Real.log (v (u i : K)) := by
  rfl

/-- The unit logarithmic exponent family of the trivial unit family is identically zero. -/
theorem unitLogExp_one {K : Type*} [Field K] {ι : Type*} :
    unitLogExp (1 : ι → (𝓞 K)ˣ) = 0 := by
  ext v i
  simp [unitLogExp_apply]

/-- `unitLogExp` converts pointwise multiplication of unit families into addition of exponent
families. -/
theorem unitLogExp_mul {K : Type*} [Field K] {ι : Type*} (u₁ u₂ : ι → (𝓞 K)ˣ) :
    unitLogExp (u₁ * u₂) = unitLogExp u₁ + unitLogExp u₂ := by
  ext v i
  have h₁ : v (u₁ i : K) ≠ 0 := (v.pos (NumberField.Units.coe_ne_zero (u₁ i))).ne'
  have h₂ : v (u₂ i : K) ≠ 0 := (v.pos (NumberField.Units.coe_ne_zero (u₂ i))).ne'
  simp only [unitLogExp_apply, Pi.mul_apply, Pi.add_apply, NumberField.Units.coe_mul, map_mul,
    Real.log_mul h₁ h₂]

/-- `unitLogExp` converts pointwise inversion of unit families into negation of exponent
families. -/
theorem unitLogExp_inv {K : Type*} [Field K] {ι : Type*} (u : ι → (𝓞 K)ˣ) :
    unitLogExp u⁻¹ = -unitLogExp u := by
  ext v i
  have hcoe : ((u⁻¹ i : (𝓞 K)ˣ) : K) = (u i : K)⁻¹ := by
    change (((u i)⁻¹ : (𝓞 K)ˣ) : K) = (u i : K)⁻¹
    rw [← zpow_neg_one (u i), NumberField.Units.coe_zpow, zpow_neg_one]
  simp only [unitLogExp_apply, Pi.neg_apply, hcoe, map_inv₀, Real.log_inv]

/-- `unitLogExp` converts pointwise division of unit families into subtraction of exponent
families. -/
theorem unitLogExp_div {K : Type*} [Field K] {ι : Type*} (u₁ u₂ : ι → (𝓞 K)ˣ) :
    unitLogExp (u₁ / u₂) = unitLogExp u₁ - unitLogExp u₂ := by
  rw [div_eq_mul_inv, unitLogExp_mul, unitLogExp_inv, sub_eq_add_neg]

/-- `unitLogExp` converts natural-number powers of unit families into scalar multiples. -/
theorem unitLogExp_pow {K : Type*} [Field K] {ι : Type*} (u : ι → (𝓞 K)ˣ) (n : ℕ) :
    unitLogExp (u ^ n) = (n : ℝ) • unitLogExp u := by
  ext v i
  simp only [unitLogExp_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul,
    NumberField.Units.coe_pow, map_pow, Real.log_pow]

/-- `unitLogExp` converts integer powers of unit families into real scalar multiples. -/
theorem unitLogExp_zpow {K : Type*} [Field K] {ι : Type*} (u : ι → (𝓞 K)ˣ) (n : ℤ) :
    unitLogExp (u ^ n) = (n : ℝ) • unitLogExp u := by
  ext v i
  have hcoe : (((u ^ n) i : (𝓞 K)ˣ) : K) = (u i : K) ^ n := by
    change ((u i ^ n : (𝓞 K)ˣ) : K) = (u i : K) ^ n
    exact NumberField.Units.coe_zpow (u i) n
  simp only [unitLogExp_apply, Pi.smul_apply, smul_eq_mul, hcoe, map_zpow₀, Real.log_zpow]

/-- Every integral unit has absolute value `1` at every finite place of `K`. -/
theorem finitePlace_apply_unit_eq_one {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (u : (𝓞 K)ˣ) :
    v (u : K) = 1 := by
  have h₁ : v (u : K) ≤ 1 := FinitePlace.apply_le_one v (u : 𝓞 K)
  have h₂ : v ((u⁻¹ : (𝓞 K)ˣ) : K) ≤ 1 := FinitePlace.apply_le_one v ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  have hmul : v (u : K) * v ((u⁻¹ : (𝓞 K)ˣ) : K) = 1 := by
    rw [← map_mul, ← NumberField.Units.coe_mul, mul_inv_cancel, NumberField.Units.coe_one, map_one]
  have hnonneg₁ : 0 ≤ v (u : K) := apply_nonneg _ _
  have _hnonneg₂ : 0 ≤ v ((u⁻¹ : (𝓞 K)ˣ) : K) := apply_nonneg _ _
  nlinarith

/-- A unit logarithmic exponent family vanishes at every finite place. -/
theorem unitLogExp_apply_finitePlace {K : Type*} [Field K] [NumberField K] {ι : Type*}
    (u : ι → (𝓞 K)ˣ) (v : FinitePlace K) (i : ι) :
    unitLogExp u v.1 i = 0 := by
  rw [unitLogExp_apply, ← FinitePlace.coe_apply, finitePlace_apply_unit_eq_one, Real.log_one]

/-- Summing a unit logarithmic exponent family over any finite set of finite places yields zero. -/
theorem sum_unitLogExp_finitePlace {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] (S₀ : Finset (FinitePlace K)) (u : ι → (𝓞 K)ˣ) :
    ∑ v ∈ S₀, ∑ i : ι, unitLogExp u v.1 i = 0 := by
  simp_rw [unitLogExp_apply_finitePlace]
  simp

/-- Summing absolute values of a unit logarithmic exponent family over any finite set of finite
places yields zero. -/
theorem sum_abs_unitLogExp_finitePlace {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] (S₀ : Finset (FinitePlace K)) (u : ι → (𝓞 K)ˣ) :
    ∑ v ∈ S₀, ∑ i : ι, |unitLogExp u v.1 i| = 0 := by
  simp_rw [unitLogExp_apply_finitePlace]
  simp

/-- At an infinite place `w`, multiplying `unitLogExp u w.1 i` by `w.mult` recovers the
full archimedean logarithmic coordinate `fullLogMap K (Additive.ofMul (u i)) w`. -/
theorem mult_mul_unitLogExp_eq_fullLogMap {K : Type*} [Field K] {ι : Type*}
    (u : ι → (𝓞 K)ˣ) (w : InfinitePlace K) (i : ι) :
    (w.mult : ℝ) * unitLogExp u w.1 i = fullLogMap K (Additive.ofMul (u i)) w := by
  rw [unitLogExp_apply, fullLogMap_apply]
  rfl

end UnitLogExp

/-! ### Hyperplane Orthogonality and Schmidt-Weight Gauge Invariance -/

section HyperplaneAndGauge

/-- **Product-formula trace-zero hyperplane orthogonality**: the Schmidt approximation weight of
`unitLogExp u` vanishes identically and equals the iterated sum of `fullLogMap` coordinates over
all infinite places and unit indices. -/
theorem fullLogMap_approxWeight_hyperplaneZero {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (S₀ : Finset (FinitePlace K)) (u : ι → (𝓞 K)ˣ) :
    approxWeight S₀ (unitLogExp u) = 0 ∧
      (∀ i : ι, ∑ w : InfinitePlace K, fullLogMap K (Additive.ofMul (u i)) w = 0) ∧
      approxWeight S₀ (unitLogExp u) =
        ∑ i : ι, ∑ w : InfinitePlace K, fullLogMap K (Additive.ofMul (u i)) w := by
  have hsum_full :
      approxWeight S₀ (unitLogExp u) =
        ∑ i : ι, ∑ w : InfinitePlace K, fullLogMap K (Additive.ofMul (u i)) w := by
    rw [approxWeight_def, sum_unitLogExp_finitePlace, add_zero]
    simp_rw [Finset.mul_sum, mult_mul_unitLogExp_eq_fullLogMap]
    exact Finset.sum_comm
  have hcoord : ∀ i : ι, ∑ w : InfinitePlace K, fullLogMap K (Additive.ofMul (u i)) w = 0 :=
    fun i ↦ sum_fullLogMap (u i)
  have hzero : approxWeight S₀ (unitLogExp u) = 0 := by
    rw [hsum_full]
    exact Finset.sum_eq_zero fun i _ ↦ hcoord i
  exact ⟨hzero, hcoord, hsum_full⟩

/-- A constant unit family has vanishing Schmidt approximation weight. -/
theorem approxWeight_unitLogExp_const_eq_zero {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (S₀ : Finset (FinitePlace K)) (u : (𝓞 K)ˣ) :
    approxWeight S₀ (unitLogExp (fun _ : ι ↦ u)) = 0 :=
  (fullLogMap_approxWeight_hyperplaneZero S₀ (fun _ : ι ↦ u)).1

/-- `approxWeight S₀` is invariant under adding `unitLogExp u`. -/
theorem approxWeight_add_unitLogExp {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (S₀ : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (u : ι → (𝓞 K)ˣ) :
    approxWeight S₀ (c + unitLogExp u) = approxWeight S₀ c := by
  rw [approxWeight_add, (fullLogMap_approxWeight_hyperplaneZero S₀ u).1, add_zero]

/-- `approxWeight S₀` is invariant under subtracting `unitLogExp u`. -/
theorem approxWeight_sub_unitLogExp {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (S₀ : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (u : ι → (𝓞 K)ˣ) :
    approxWeight S₀ (c - unitLogExp u) = approxWeight S₀ c := by
  rw [approxWeight_sub, (fullLogMap_approxWeight_hyperplaneZero S₀ u).1, sub_zero]

/-- For `0 < Q`, the weight factor `Q ^ approxWeight S₀` and its local product expansion are
invariant under adding `unitLogExp u`. -/
theorem rpow_approxWeight_add_unitLogExp {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (S₀ : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (u : ι → (𝓞 K)ˣ) {Q : ℝ} (hQ : 0 < Q) :
    Q ^ approxWeight S₀ (c + unitLogExp u) = Q ^ approxWeight S₀ c ∧
      (∏ v : InfinitePlace K, (∏ i, Q ^ (c v.1 i + unitLogExp u v.1 i)) ^ v.mult) *
          ∏ v ∈ S₀, ∏ i, Q ^ c v.1 i = Q ^ approxWeight S₀ c := by
  have hrpow : Q ^ approxWeight S₀ (c + unitLogExp u) = Q ^ approxWeight S₀ c := by
    rw [approxWeight_add_unitLogExp]
  refine ⟨hrpow, ?_⟩
  rw [← hrpow, rpow_approxWeight S₀ (c + unitLogExp u) hQ]
  congr 1
  refine Finset.prod_congr rfl fun v _hv ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.add_apply, Pi.add_apply, unitLogExp_apply_finitePlace, add_zero]

/-- For `S₀ = ∅`, shifting the exponent family by `unitLogExp u` leaves the ratio
`volume.real (approxBody L c Q) / ZLattice.covolume (approxModule ∅ L c Q).mixedImage`
invariant. -/
theorem volume_div_covolume_empty_add_unitLogExp {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] {L : AbsoluteValue K ℝ → ι → Module.Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.1))
    (c : AbsoluteValue K ℝ → ι → ℝ) (u : ι → (𝓞 K)ˣ) {Q : ℝ} (hQ : 0 < Q) :
    MeasureTheory.Measure.real MeasureTheory.volume (approxBody L (c + unitLogExp u) Q) /
        ZLattice.covolume (approxModule ∅ L (c + unitLogExp u) Q).mixedImage =
      MeasureTheory.Measure.real MeasureTheory.volume (approxBody L c Q) /
        ZLattice.covolume (approxModule ∅ L c Q).mixedImage ∧
      MeasureTheory.Measure.real MeasureTheory.volume (approxBody L (c + unitLogExp u) Q) /
          ZLattice.covolume (approxModule ∅ L (c + unitLogExp u) Q).mixedImage =
        approxConst ∅ L * Q ^ approxWeight ∅ c := by
  have hshift := volume_div_covolume_empty hLInf (c + unitLogExp u) hQ
  have hbase := volume_div_covolume_empty hLInf c hQ
  rw [approxWeight_add_unitLogExp] at hshift
  exact ⟨hshift.trans hbase.symm, hshift⟩

end HyperplaneAndGauge

/-! ### Real-Place Log Projection and Absolute Subspace Weights -/

section RealLogAndAbsWeight

/-- The absolute weight `approxAbsWeight S₀ (unitLogExp u)` reduces to the weighted infinite-place
sum `∑ i, ∑ w : InfinitePlace K, w.mult * |Real.log (w (u i : K))|`. -/
theorem approxAbsWeight_unitLogExp_eq_sum_infinitePlace {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (S₀ : Finset (FinitePlace K)) (u : ι → (𝓞 K)ˣ) :
    approxAbsWeight S₀ (unitLogExp u) =
      ∑ i : ι, ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w (u i : K))| := by
  rw [approxAbsWeight_def, sum_abs_unitLogExp_finitePlace, add_zero]
  simp_rw [Finset.mul_sum, unitLogExp_apply]
  exact Finset.sum_comm

/-- Decomposition of `approxAbsWeight S₀ (unitLogExp u)` into real-place `realLogProj` coordinates
and twice the complex-place log-norm coordinates. -/
theorem approxAbsWeight_unitLogExp_split {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (S₀ : Finset (FinitePlace K)) (u : ι → (𝓞 K)ˣ) :
    approxAbsWeight S₀ (unitLogExp u) =
      (∑ i : ι, ∑ w : { w : InfinitePlace K // w.IsReal },
        |realLogProj K (Additive.ofMul (u i)) w|) +
      2 * ∑ i : ι, ∑ w : { w : InfinitePlace K // w.IsComplex },
        |Real.log (w.1 (u i : K))| := by
  rw [approxAbsWeight_unitLogExp_eq_sum_infinitePlace]
  have hsplit : ∀ i : ι,
      (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w (u i : K))|) =
        (∑ w : { w : InfinitePlace K // w.IsReal },
          |realLogProj K (Additive.ofMul (u i)) w|) +
        2 * ∑ w : { w : InfinitePlace K // w.IsComplex }, |Real.log (w.1 (u i : K))| := by
    intro i
    rw [InfinitePlace.sum_eq_sum_add_sum
      (fun w : InfinitePlace K ↦ (w.mult : ℝ) * |Real.log (w (u i : K))|)]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [w.2.mult_eq_one, Nat.cast_one, one_mul, realLogProj_apply]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [w.2.mult_eq_two, Nat.cast_ofNat]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Real-place log projection and totally positive absolute weight bridge**: for any family
`u : ι → (𝓞 K)ˣ` of totally real-positive units, `approxAbsWeight S₀ (unitLogExp u)` splits into
the real-place `realLogProj` sum (agreeing with `Real.log` of real embeddings) plus twice the
complex-place sum, dominates the real-place sum with equality when `K` is totally real, and
satisfies the split trace-zero identity. -/
theorem realLogProj_totallyPositive_approxAbsWeight {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (S₀ : Finset (FinitePlace K)) (u : ι → (𝓞 K)ˣ)
    (hu : ∀ i, u i ∈ totallyPositiveIntegerUnits (K := K)) :
    approxAbsWeight S₀ (unitLogExp u) =
      (∑ i : ι, ∑ w : { w : InfinitePlace K // w.IsReal },
        |realLogProj K (Additive.ofMul (u i)) w|) +
      2 * ∑ i : ι, ∑ w : { w : InfinitePlace K // w.IsComplex },
        |Real.log (w.1 (u i : K))| ∧
    (∀ i : ι, ∀ w : InfinitePlace K, ∀ hw : w.IsReal,
      realLogProj K (Additive.ofMul (u i)) ⟨w, hw⟩ =
        Real.log (InfinitePlace.embedding_of_isReal hw (u i : K))) ∧
    (∑ i : ι, ∑ w : { w : InfinitePlace K // w.IsReal },
      |realLogProj K (Additive.ofMul (u i)) w|) ≤ approxAbsWeight S₀ (unitLogExp u) ∧
    (IsTotallyReal K →
      approxAbsWeight S₀ (unitLogExp u) =
        ∑ i : ι, ∑ w : { w : InfinitePlace K // w.IsReal },
          |realLogProj K (Additive.ofMul (u i)) w|) ∧
    (∀ i : ι,
      (∑ w : { w : InfinitePlace K // w.IsReal }, realLogProj K (Additive.ofMul (u i)) w) +
        2 * ∑ w : { w : InfinitePlace K // w.IsComplex }, Real.log (w.1 (u i : K)) = 0) := by
  have hsplit := approxAbsWeight_unitLogExp_split S₀ u
  have hreal_emb : ∀ i : ι, ∀ w : InfinitePlace K, ∀ hw : w.IsReal,
      realLogProj K (Additive.ofMul (u i)) ⟨w, hw⟩ =
        Real.log (InfinitePlace.embedding_of_isReal hw (u i : K)) :=
    fun i w hw ↦ realLogProj_apply_of_mem_totallyPositiveIntegerUnits (hu i) ⟨w, hw⟩
  have hcomplex_nonneg :
      0 ≤ 2 * ∑ i : ι, ∑ w : { w : InfinitePlace K // w.IsComplex },
        |Real.log (w.1 (u i : K))| := by
    positivity
  have hdom :
      (∑ i : ι, ∑ w : { w : InfinitePlace K // w.IsReal },
        |realLogProj K (Additive.ofMul (u i)) w|) ≤ approxAbsWeight S₀ (unitLogExp u) := by
    rw [hsplit]
    exact le_add_of_nonneg_right hcomplex_nonneg
  have htot :
      IsTotallyReal K →
        approxAbsWeight S₀ (unitLogExp u) =
          ∑ i : ι, ∑ w : { w : InfinitePlace K // w.IsReal },
            |realLogProj K (Additive.ofMul (u i)) w| := by
    intro hTR
    have hcomp_empty : { w : InfinitePlace K // w.IsComplex } → False :=
      fun w ↦ (not_isReal_iff_isComplex.mpr w.2) (hTR.isReal w.1)
    have hcomp_zero :
        (∑ i : ι, ∑ w : { w : InfinitePlace K // w.IsComplex },
          |Real.log (w.1 (u i : K))|) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      exact (hcomp_empty w).elim
    rw [hsplit, hcomp_zero, mul_zero, add_zero]
  have htrace : ∀ i : ι,
      (∑ w : { w : InfinitePlace K // w.IsReal }, realLogProj K (Additive.ofMul (u i)) w) +
        2 * ∑ w : { w : InfinitePlace K // w.IsComplex }, Real.log (w.1 (u i : K)) = 0 := by
    intro i
    have hsum := sum_fullLogMap (u i)
    rw [InfinitePlace.sum_eq_sum_add_sum (fun w ↦ fullLogMap K (Additive.ofMul (u i)) w)] at hsum
    have h1 :
        (∑ w : { w : InfinitePlace K // w.IsReal },
          fullLogMap K (Additive.ofMul (u i)) w.1) =
          ∑ w : { w : InfinitePlace K // w.IsReal },
            realLogProj K (Additive.ofMul (u i)) w := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [fullLogMap_apply, w.2.mult_eq_one, Nat.cast_one, one_mul, realLogProj_apply]
    have h2 :
        (∑ w : { w : InfinitePlace K // w.IsComplex },
          fullLogMap K (Additive.ofMul (u i)) w.1) =
          2 * ∑ w : { w : InfinitePlace K // w.IsComplex }, Real.log (w.1 (u i : K)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [fullLogMap_apply, w.2.mult_eq_two, Nat.cast_ofNat]
    rw [h1, h2] at hsum
    exact hsum
  exact ⟨hsplit, hreal_emb, hdom, htot, htrace⟩

/-- Over a totally real number field `K`, `approxAbsWeight S₀ (unitLogExp u)` equals the exact
$\ell^1$-norm of the real-place logarithmic projection `realLogProj`. -/
theorem approxAbsWeight_unitLogExp_totallyReal {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] {ι : Type*} [Fintype ι] (S₀ : Finset (FinitePlace K))
    (u : ι → (𝓞 K)ˣ) :
    approxAbsWeight S₀ (unitLogExp u) =
      ∑ i : ι, ∑ w : { w : InfinitePlace K // w.IsReal },
        |realLogProj K (Additive.ofMul (u i)) w| := by
  rw [approxAbsWeight_unitLogExp_split]
  have hcomp_zero :
      (∑ i : ι, ∑ w : { w : InfinitePlace K // w.IsComplex },
        |Real.log (w.1 (u i : K))|) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    exact ((not_isReal_iff_isComplex.mpr w.2) (IsTotallyReal.isReal w.1)).elim
  rw [hcomp_zero, mul_zero, add_zero]

/-- For every index `i : ι`, the sup-norm of `realLogProj K (Additive.ofMul (u i))` is bounded by
`approxAbsWeight S₀ (unitLogExp u)`. -/
theorem norm_realLogProj_le_approxAbsWeight {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (S₀ : Finset (FinitePlace K)) (u : ι → (𝓞 K)ˣ) (i : ι) :
    ‖realLogProj K (Additive.ofMul (u i))‖ ≤ approxAbsWeight S₀ (unitLogExp u) := by
  have hnonneg : 0 ≤ approxAbsWeight S₀ (unitLogExp u) := approxAbsWeight_nonneg S₀ _
  rw [pi_norm_le_iff_of_nonneg hnonneg]
  intro w
  have hw_le_sum :
      ‖realLogProj K (Additive.ofMul (u i)) w‖ ≤
        ∑ w' : { w' : InfinitePlace K // w'.IsReal },
          |realLogProj K (Additive.ofMul (u i)) w'| := by
    simpa [Real.norm_eq_abs] using Finset.single_le_sum
      (f := fun w' : { w' : InfinitePlace K // w'.IsReal } ↦
        |realLogProj K (Additive.ofMul (u i)) w'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
  have hsum_le_i :
      (∑ w' : { w' : InfinitePlace K // w'.IsReal },
        |realLogProj K (Additive.ofMul (u i)) w'|) ≤
        ∑ j : ι, ∑ w' : { w' : InfinitePlace K // w'.IsReal },
          |realLogProj K (Additive.ofMul (u j)) w'| :=
    Finset.single_le_sum
      (f := fun j : ι ↦ ∑ w' : { w' : InfinitePlace K // w'.IsReal },
        |realLogProj K (Additive.ofMul (u j)) w'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hreal_le :
      (∑ j : ι, ∑ w' : { w' : InfinitePlace K // w'.IsReal },
        |realLogProj K (Additive.ofMul (u j)) w'|) ≤
        approxAbsWeight S₀ (unitLogExp u) := by
    rw [approxAbsWeight_unitLogExp_split]
    exact le_add_of_nonneg_right (by positivity)
  exact hw_le_sum.trans (hsum_le_i.trans hreal_le)

/-- Only finitely many elements `u` of an admissible unit subgroup `U` have absolute weight
`approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ (u : (𝓞 K)ˣ)))` bounded by a given `r : ℝ`. -/
theorem finite_approxAbsWeight_le_of_isAdmissibleSubgroup {K : Type*} [Field K] [NumberField K]
    (hs : 0 < nrRealPlaces K) {U : Subgroup (𝓞 K)ˣ} (hU : IsAdmissibleSubgroup K U)
    (S₀ : Finset (FinitePlace K)) (r : ℝ) :
    Set.Finite { u : U |
      approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ (u : (𝓞 K)ˣ))) ≤ r } := by
  classical
  refine (hU.finite_preimage_closedBall hs r).subset fun u hu ↦ ?_
  rw [Set.mem_ofPred_eq, mem_closedBall_zero_iff]
  exact (norm_realLogProj_le_approxAbsWeight S₀ (fun _ : Unit ↦ (u : (𝓞 K)ˣ)) ()).trans hu

/-- Only finitely many `ι`-indexed families `u : ι → U` in an admissible unit subgroup `U` have
absolute weight `approxAbsWeight S₀ (unitLogExp fun i ↦ (u i : (𝓞 K)ˣ))` bounded by `r : ℝ`. -/
theorem finite_approxAbsWeight_family_le_of_isAdmissibleSubgroup {K : Type*} [Field K]
    [NumberField K] {ι : Type*} [Fintype ι] (hs : 0 < nrRealPlaces K)
    {U : Subgroup (𝓞 K)ˣ} (hU : IsAdmissibleSubgroup K U)
    (S₀ : Finset (FinitePlace K)) (r : ℝ) :
    Set.Finite { u : ι → U |
      approxAbsWeight S₀ (unitLogExp (fun i ↦ (u i : (𝓞 K)ˣ))) ≤ r } := by
  classical
  let B : Set U := { v : U |
    realLogProj K (Additive.ofMul (v : (𝓞 K)ˣ)) ∈ Metric.closedBall 0 r }
  have hB : B.Finite := hU.finite_preimage_closedBall hs r
  refine (Set.Finite.pi' (fun _ : ι ↦ hB)).subset fun u hu i ↦ ?_
  rw [Set.mem_ofPred_eq, mem_closedBall_zero_iff]
  exact (norm_realLogProj_le_approxAbsWeight S₀ (fun j ↦ (u j : (𝓞 K)ˣ)) i).trans hu

/-- Every vector in the real-log space can be translated by the `realLogProj` image of an element
`u` of an admissible unit subgroup `U` into a uniform closed ball while keeping
`approxWeight S₀ (unitLogExp (fun _ : Unit ↦ (u : (𝓞 K)ˣ))) = 0`. -/
theorem exists_add_realLogProj_mem_closedBall_and_approxWeight_zero {K : Type*} [Field K]
    [NumberField K] {U : Subgroup (𝓞 K)ˣ} (hU : IsAdmissibleSubgroup K U)
    (S₀ : Finset (FinitePlace K)) :
    ∃ R : ℝ, ∀ y : ({ w : InfinitePlace K // w.IsReal } → ℝ),
      ∃ u : U,
        y + realLogProj K (Additive.ofMul (u : (𝓞 K)ˣ)) ∈ Metric.closedBall 0 R ∧
        approxWeight S₀ (unitLogExp (fun _ : Unit ↦ (u : (𝓞 K)ˣ))) = 0 := by
  obtain ⟨R, hR⟩ := hU.exists_add_mem_closedBall
  refine ⟨R, fun y ↦ ?_⟩
  obtain ⟨u, hu⟩ := hR y
  exact ⟨u, hu, approxWeight_unitLogExp_const_eq_zero S₀ (u : (𝓞 K)ˣ)⟩

/-- **Torsion characterization of vanishing absolute weight**: `approxAbsWeight S₀ (unitLogExp u)`
vanishes if and only if every unit `u i` lies in the torsion subgroup `NumberField.Units.torsion K`.
-/
theorem approxAbsWeight_unitLogExp_eq_zero_iff {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (S₀ : Finset (FinitePlace K)) (u : ι → (𝓞 K)ˣ) :
    approxAbsWeight S₀ (unitLogExp u) = 0 ↔ ∀ i : ι, u i ∈ torsion K := by
  rw [approxAbsWeight_unitLogExp_eq_sum_infinitePlace]
  have hterm : ∀ i : ι, ∀ w : InfinitePlace K,
      0 ≤ (w.mult : ℝ) * |Real.log (w (u i : K))| :=
    fun i w ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun w _ ↦ hterm i w)]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h i
    rw [mem_torsion]
    intro w
    have hi := Finset.sum_eq_zero_iff_of_nonneg (fun w' _ ↦ hterm i w') |>.mp (h i) w
      (Finset.mem_univ w)
    have hmult : (w.mult : ℝ) ≠ 0 := InfinitePlace.mult_coe_ne_zero
    have hlog0 : Real.log (w (u i : K)) = 0 :=
      abs_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hmult)
    have hpos : 0 < w (u i : K) := pos_at_place (u i) w
    rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hneg
    · exact (hpos.ne' h0).elim
    · exact h1
    · linarith
  · intro h i
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hw1 : w (u i : K) = 1 := (mem_torsion K).mp (h i) w
    simp [hw1]

/-- Positivity of `approxAbsWeight S₀ (unitLogExp u)` is equivalent to at least one `u i` having
infinite order (`u i ∉ torsion K`). -/
theorem approxAbsWeight_unitLogExp_pos_iff {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (S₀ : Finset (FinitePlace K)) (u : ι → (𝓞 K)ˣ) :
    0 < approxAbsWeight S₀ (unitLogExp u) ↔ ∃ i : ι, u i ∉ torsion K := by
  have hnonneg : 0 ≤ approxAbsWeight S₀ (unitLogExp u) := approxAbsWeight_nonneg S₀ _
  rw [lt_iff_le_and_ne, and_iff_right hnonneg, ne_comm, ne_eq,
    approxAbsWeight_unitLogExp_eq_zero_iff]
  push Not
  rfl

/-- Every vector `x ∈ realLogSubmodule K U` is the real-place projection of a unit `u ∈ U`
whose `fullLogMap` coordinates sum to zero across real and complex places. -/
theorem realLogSubmodule_mem_sum_fullLogMap {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {x : { w : InfinitePlace K // w.IsReal } → ℝ}
    (hx : x ∈ realLogSubmodule K U) :
    ∃ u ∈ U,
      realLogProj K (Additive.ofMul u) = x ∧
      ∑ w : InfinitePlace K, fullLogMap K (Additive.ofMul u) w = 0 ∧
      (∑ w : { w : InfinitePlace K // w.IsReal }, x w) +
        ∑ w : { w : InfinitePlace K // w.IsComplex },
          fullLogMap K (Additive.ofMul u) w.1 = 0 := by
  obtain ⟨u, huU, rfl⟩ := mem_realLogSubmodule_iff.mp hx
  refine ⟨u, huU, rfl, sum_fullLogMap u, ?_⟩
  have hsum := sum_fullLogMap u
  rw [InfinitePlace.sum_eq_sum_add_sum (fun w ↦ fullLogMap K (Additive.ofMul u) w)] at hsum
  have hreal :
      (∑ w : { w : InfinitePlace K // w.IsReal }, fullLogMap K (Additive.ofMul u) w.1) =
        ∑ w : { w : InfinitePlace K // w.IsReal }, realLogProj K (Additive.ofMul u) w := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [fullLogMap_apply, w.2.mult_eq_one, Nat.cast_one, one_mul, realLogProj_apply]
  rwa [hreal] at hsum

end RealLogAndAbsWeight

/-! ### Concrete Real-Quadratic, Mixed-Signature Cubic, and Torsion Witnesses -/

section ConcreteWitnesses

private theorem monic_goldenQuad_int : (X ^ 2 - X - 1 : ℤ[X]).Monic := by
  have h1 : (X ^ 2 - X : ℤ[X]).Monic :=
    (monic_X_pow 2).sub_of_left (by rw [degree_X_pow, degree_X]; decide)
  refine h1.sub_of_left ?_
  have hdeg : (X ^ 2 - X : ℤ[X]).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X]; decide),
      natDegree_X_pow]
  rw [degree_eq_natDegree h1.ne_zero, hdeg, degree_one]
  decide

private theorem irreducible_goldenQuad_int : Irreducible (X ^ 2 - X - 1 : ℤ[X]) := by
  let fℤ : ℤ[X] := X ^ 2 - X - 1
  let φ₂ := Int.castRingHom (ZMod 2)
  let f₂ : (ZMod 2)[X] := fℤ.map φ₂
  have hf₂_natDeg : f₂.natDegree = 2 := by
    rw [Monic.natDegree_map monic_goldenQuad_int]
    have hdeg1 : (X ^ 2 - X : ℤ[X]).natDegree = 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X]; decide),
        natDegree_X_pow]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hdeg1, natDegree_one]; decide), hdeg1]
  have hf₂_irr : Irreducible f₂ := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hf₂_natDeg]; decide) fun x hx ↦ ?_
    rw [IsRoot, eval_map] at hx
    simp only [fℤ, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at hx
    fin_cases x <;> revert hx <;> decide
  exact Monic.irreducible_of_irreducible_map φ₂ fℤ monic_goldenQuad_int hf₂_irr

private noncomputable def goldenQuadPoly : ℚ[X] :=
  X ^ 2 - X - 1

private theorem irreducible_goldenQuadPoly : Irreducible goldenQuadPoly := by
  dsimp [goldenQuadPoly]
  have hmap : (X ^ 2 - X - 1 : ℚ[X]) = (X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ) := by
    simp
  rw [hmap]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (Monic.isPrimitive monic_goldenQuad_int)).mp irreducible_goldenQuad_int

private local instance instFactIrreducibleGoldenQuadPoly : Fact (Irreducible goldenQuadPoly) :=
  ⟨irreducible_goldenQuadPoly⟩

private abbrev GoldenQuadField : Type := AdjoinRoot goldenQuadPoly

private theorem root_goldenQuad_eq_zero :
    AdjoinRoot.root goldenQuadPoly ^ 2 - AdjoinRoot.root goldenQuadPoly - 1 = 0 := by
  have hr : eval₂ (AdjoinRoot.of goldenQuadPoly) (AdjoinRoot.root goldenQuadPoly)
      (X ^ 2 - X - 1) = 0 :=
    AdjoinRoot.eval₂_root goldenQuadPoly
  simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] using hr

private noncomputable def goldenQuadGen : 𝓞 GoldenQuadField :=
  ⟨AdjoinRoot.root goldenQuadPoly, by
    refine ⟨X ^ 2 - X - 1, monic_goldenQuad_int, ?_⟩
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
    exact root_goldenQuad_eq_zero⟩

private theorem goldenQuadGen_minpoly : minpoly ℤ goldenQuadGen = X ^ 2 - X - 1 := by
  have hint : IsIntegral ℤ goldenQuadGen := by
    refine ⟨X ^ 2 - X - 1, monic_goldenQuad_int, ?_⟩
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
    exact Subtype.ext root_goldenQuad_eq_zero
  apply map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ GoldenQuadField hint]
  have hcoe : algebraMap (𝓞 GoldenQuadField) GoldenQuadField goldenQuadGen =
      AdjoinRoot.root goldenQuadPoly := rfl
  rw [hcoe]
  have hmonℚ : goldenQuadPoly.Monic := by
    dsimp [goldenQuadPoly]
    have h1 : (X ^ 2 - X : ℚ[X]).Monic :=
      (monic_X_pow 2).sub_of_left (by rw [degree_X_pow, degree_X]; decide)
    refine h1.sub_of_left ?_
    have hdeg : (X ^ 2 - X : ℚ[X]).natDegree = 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X]; decide),
        natDegree_X_pow]
    rw [degree_eq_natDegree h1.ne_zero, hdeg, degree_one]
    decide
  have hminℚ : minpoly ℚ (AdjoinRoot.root goldenQuadPoly) = goldenQuadPoly :=
    (minpoly.eq_of_irreducible_of_monic irreducible_goldenQuadPoly
      (AdjoinRoot.eval₂_root goldenQuadPoly) hmonℚ).symm
  rw [hminℚ]
  dsimp [goldenQuadPoly]
  simp

private theorem goldenQuadGen_adjoin :
    Algebra.adjoin ℚ {(goldenQuadGen : GoldenQuadField)} = ⊤ :=
  AdjoinRoot.adjoinRoot_eq_top

/- **Unconditional concrete real-quadratic witness**: in
`GoldenQuadField = AdjoinRoot (X ^ 2 - X - 1)`, the golden-ratio unit `u` with
`(u : 𝓞 GoldenQuadField) = goldenQuadGen` satisfies `u ≠ 1`, `u ^ 2 ∈ totallyPositiveIntegerUnits`,
vanishing `approxWeight`, exact `approxAbsWeight` equal to `2 * Real.log Real.goldenRatio`, and
exact `realLogProj` identities for `u ^ 2`. -/
example :
    ∃ u : (𝓞 GoldenQuadField)ˣ,
      (u : 𝓞 GoldenQuadField) = goldenQuadGen ∧
      nrRealPlaces GoldenQuadField = 2 ∧
      nrComplexPlaces GoldenQuadField = 0 ∧
      u ≠ 1 ∧
      u ^ 2 ∈ totallyPositiveIntegerUnits (K := GoldenQuadField) ∧
      ∑ w : InfinitePlace GoldenQuadField,
        fullLogMap GoldenQuadField (Additive.ofMul u) w = 0 ∧
      (∀ S₀ : Finset (FinitePlace GoldenQuadField),
        approxWeight S₀ (unitLogExp (fun _ : Unit ↦ u)) = 0) ∧
      (∀ S₀ : Finset (FinitePlace GoldenQuadField),
        approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ u)) = 2 * Real.log Real.goldenRatio ∧
        0 < approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ u))) ∧
      (∀ S₀ : Finset (FinitePlace GoldenQuadField),
        approxWeight S₀ (unitLogExp (fun _ : Unit ↦ u ^ 2)) = 0) ∧
      ∑ w : { w : InfinitePlace GoldenQuadField // w.IsReal },
        realLogProj GoldenQuadField (Additive.ofMul (u ^ 2)) w = 0 ∧
      (∀ S₀ : Finset (FinitePlace GoldenQuadField),
        ∑ w : { w : InfinitePlace GoldenQuadField // w.IsReal },
          |realLogProj GoldenQuadField (Additive.ofMul (u ^ 2)) w| =
            approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ u ^ 2)) ∧
        approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ u ^ 2)) = 4 * Real.log Real.goldenRatio ∧
        0 < approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ u ^ 2))) := by
  let u : (𝓞 GoldenQuadField)ˣ := Units.mkOfMulEqOne goldenQuadGen (goldenQuadGen - 1)
    (TauCeti.NumberField.Sqrt5.mul_sub_one_eq_one goldenQuadGen_minpoly)
  have hu_coe : (u : 𝓞 GoldenQuadField) = goldenQuadGen := Units.val_mkOfMulEqOne _
  have hu_K : (u : GoldenQuadField) = (goldenQuadGen : GoldenQuadField) := by
    rw [← NumberField.Units.coe_coe, hu_coe]
  have hreal2 := TauCeti.NumberField.Sqrt5.nrRealPlaces_eq_two goldenQuadGen_minpoly
    goldenQuadGen_adjoin
  have hcomp0 := TauCeti.NumberField.Sqrt5.nrComplexPlaces_eq_zero goldenQuadGen_minpoly
    goldenQuadGen_adjoin
  have hTR : IsTotallyReal GoldenQuadField :=
    TauCeti.NumberField.Sqrt5.isTotallyReal goldenQuadGen_minpoly goldenQuadGen_adjoin
  obtain ⟨w₁, w₂, hwne, hcard_univ, hw₁_pos, _hw₂_neg⟩ :=
    TauCeti.NumberField.Sqrt5.exists_realPlaces_pos_neg goldenQuadGen_minpoly goldenQuadGen_adjoin
  let φ₁ : ℝ := InfinitePlace.embedding_of_isReal w₁.2 (goldenQuadGen : GoldenQuadField)
  let φ₂ : ℝ := InfinitePlace.embedding_of_isReal w₂.2 (goldenQuadGen : GoldenQuadField)
  have hθ_eq : (goldenQuadGen : GoldenQuadField) ^ 2 - (goldenQuadGen : GoldenQuadField) - 1 =
    0 := by
    have h := minpoly.aeval ℤ goldenQuadGen
    simp only [goldenQuadGen_minpoly, map_sub, map_pow, aeval_X, map_one] at h
    exact_mod_cast congrArg ((↑) : 𝓞 GoldenQuadField → GoldenQuadField) h
  have hφ₁_sq : φ₁ ^ 2 = φ₁ + 1 := by
    have h := congrArg (InfinitePlace.embedding_of_isReal w₁.2) hθ_eq
    simp only [map_sub, map_pow, map_one, map_zero] at h
    linear_combination h
  have hφ₁_eq : φ₁ = Real.goldenRatio := by
    have hdiff : (φ₁ - Real.goldenRatio) * (φ₁ + Real.goldenRatio - 1) = 0 := by
      have hgold := Real.goldenRatio_sq
      linear_combination hφ₁_sq - hgold
    have hpos : 0 < φ₁ + Real.goldenRatio - 1 := by linarith [Real.one_lt_goldenRatio]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
  have hprod : φ₁ * φ₂ = -1 :=
    TauCeti.NumberField.Sqrt5.embedding_of_isReal_mul_embedding_of_isReal_eq_neg_one
      goldenQuadGen_minpoly goldenQuadGen_adjoin w₁.2 w₂.2 (Subtype.coe_injective.ne hwne)
  have hw₁_val : w₁.1 (u : GoldenQuadField) = Real.goldenRatio := by
    rw [hu_K, ← InfinitePlace.norm_embedding_of_isReal w₁.2, Real.norm_eq_abs, abs_of_pos hw₁_pos]
    exact hφ₁_eq
  have hw₂_val : w₂.1 (u : GoldenQuadField) = Real.goldenRatio⁻¹ := by
    rw [hu_K, ← InfinitePlace.norm_embedding_of_isReal w₂.2, Real.norm_eq_abs]
    have habs_prod : |φ₁| * |φ₂| = 1 := by
      rw [← abs_mul, hprod, abs_neg, abs_one]
    have habs₁ : |φ₁| = Real.goldenRatio := (abs_of_pos hw₁_pos).trans hφ₁_eq
    rw [habs₁] at habs_prod
    exact (eq_inv_of_mul_eq_one_right habs_prod)
  have hlog_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlog_w₁ : |realLogProj GoldenQuadField (Additive.ofMul u) w₁| =
    Real.log Real.goldenRatio := by
    rw [realLogProj_apply, hw₁_val, abs_of_pos hlog_pos]
  have hlog_w₂ : |realLogProj GoldenQuadField (Additive.ofMul u) w₂| =
    Real.log Real.goldenRatio := by
    rw [realLogProj_apply, hw₂_val, Real.log_inv, abs_neg, abs_of_pos hlog_pos]
  have hu_ne : u ≠ 1 := by
    intro h1
    have hw1 : w₁.1 (u : GoldenQuadField) = 1 := by
      rw [h1, NumberField.Units.coe_one, map_one]
    rw [hw₁_val] at hw1
    linarith [Real.one_lt_goldenRatio]
  have hu_abs : ∀ S₀ : Finset (FinitePlace GoldenQuadField),
      approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ u)) = 2 * Real.log Real.goldenRatio := by
    classical
    intro S₀
    rw [approxAbsWeight_unitLogExp_totallyReal, Finset.univ_unique, Finset.sum_singleton,
      hcard_univ, Finset.sum_pair hwne, hlog_w₁, hlog_w₂]
    ring
  have hu2_tp : u ^ 2 ∈ totallyPositiveIntegerUnits (K := GoldenQuadField) :=
    sq_mem_totallyPositiveIntegerUnits u
  have hbridge := realLogProj_totallyPositive_approxAbsWeight ∅ (fun _ : Unit ↦ u ^ 2)
    (fun _ ↦ hu2_tp)
  have hu2_trace :
      ∑ w : { w : InfinitePlace GoldenQuadField // w.IsReal },
        realLogProj GoldenQuadField (Additive.ofMul (u ^ 2)) w = 0 := by
    have htr := hbridge.2.2.2.2 ()
    have hcomp_zero :
        (∑ w : { w : InfinitePlace GoldenQuadField // w.IsComplex },
          Real.log (w.1 ((u ^ 2 : (𝓞 GoldenQuadField)ˣ) : GoldenQuadField))) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      exact ((not_isReal_iff_isComplex.mpr w.2) (hTR.isReal w.1)).elim
    rwa [hcomp_zero, mul_zero, add_zero] at htr
  have hu2_exp : unitLogExp (fun _ : Unit ↦ u ^ 2) = (2 : ℝ) • unitLogExp (fun _ : Unit ↦ u) := by
    have hpow_fun : (fun _ : Unit ↦ u ^ 2) = (fun _ : Unit ↦ u) ^ (2 : ℕ) := by
      ext ⟨⟩
      rfl
    rw [hpow_fun, unitLogExp_pow, Nat.cast_ofNat]
  have hu2_abs : ∀ S₀ : Finset (FinitePlace GoldenQuadField),
      approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ u ^ 2)) = 4 * Real.log Real.goldenRatio := by
    intro S₀
    rw [hu2_exp, approxAbsWeight_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hu_abs S₀]
    ring
  refine ⟨u, hu_coe, hreal2, hcomp0, hu_ne, hu2_tp, sum_fullLogMap u,
    fun S₀ ↦ approxWeight_unitLogExp_const_eq_zero S₀ u,
    fun S₀ ↦ ⟨hu_abs S₀, by rw [hu_abs S₀]; positivity⟩,
    fun S₀ ↦ approxWeight_unitLogExp_const_eq_zero S₀ (u ^ 2),
    hu2_trace, fun S₀ ↦ ?_⟩
  have htot := (realLogProj_totallyPositive_approxAbsWeight S₀ (fun _ : Unit ↦ u ^ 2)
    (fun _ ↦ hu2_tp)).2.2.2.1 hTR
  rw [Finset.univ_unique, Finset.sum_singleton] at htot
  refine ⟨htot.symm, hu2_abs S₀, by rw [hu2_abs S₀]; positivity⟩

/- **Concrete mixed-signature cubic witness**: in `Cubic23Field`, the admissible fundamental unit
`cubic23FundamentalUnit` is totally real-positive and non-torsion, has vanishing `approxWeight`,
strictly positive `approxAbsWeight`, and its `approxAbsWeight` equals `2 * |realLogProj ... w₀|`
at the unique real infinite place `w₀`. -/
example :
    nrRealPlaces Cubic23Field = 1 ∧
    nrComplexPlaces Cubic23Field = 1 ∧
    IsAdmissibleSubgroup Cubic23Field (Subgroup.zpowers cubic23FundamentalUnit) ∧
    cubic23FundamentalUnit ∈ totallyPositiveIntegerUnits (K := Cubic23Field) ∧
    cubic23FundamentalUnit ∉ torsion Cubic23Field ∧
    ∑ w : InfinitePlace Cubic23Field,
      fullLogMap Cubic23Field (Additive.ofMul cubic23FundamentalUnit) w = 0 ∧
    (∀ S₀ : Finset (FinitePlace Cubic23Field),
      approxWeight S₀ (unitLogExp (fun _ : Unit ↦ cubic23FundamentalUnit)) = 0) ∧
    (∀ S₀ : Finset (FinitePlace Cubic23Field),
      0 < approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ cubic23FundamentalUnit))) ∧
    (∃ w₀ : { w : InfinitePlace Cubic23Field // w.IsReal },
      ∀ S₀ : Finset (FinitePlace Cubic23Field),
        approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ cubic23FundamentalUnit)) =
          2 * |realLogProj Cubic23Field (Additive.ofMul cubic23FundamentalUnit) w₀|) := by
  have hadm := isAdmissibleSubgroup_zpowers_cubic23FundamentalUnit
  have hadm' := (isAdmissibleSubgroup_iff _).mp hadm
  have htp : cubic23FundamentalUnit ∈ totallyPositiveIntegerUnits (K := Cubic23Field) :=
    hadm'.1 (Subgroup.mem_zpowers cubic23FundamentalUnit)
  have hnot_tor : cubic23FundamentalUnit ∉ torsion Cubic23Field := by
    intro htor
    have hhs : 0 < nrRealPlaces Cubic23Field := by
      rw [nrRealPlaces_cubic23Field]
      exact one_pos
    have hlog0 : realLogProj Cubic23Field (Additive.ofMul cubic23FundamentalUnit) =
        realLogProj Cubic23Field (Additive.ofMul (1 : (𝓞 Cubic23Field)ˣ)) := by
      ext w
      have hw1 : w.1 (cubic23FundamentalUnit : Cubic23Field) = 1 :=
        (mem_torsion Cubic23Field).mp htor w.1
      simp [realLogProj_apply, hw1]
    have hu1 : (⟨cubic23FundamentalUnit, Subgroup.mem_zpowers cubic23FundamentalUnit⟩ :
        Subgroup.zpowers cubic23FundamentalUnit) = 1 :=
      hadm.injective_realLogProj hhs hlog0
    have hval1 : cubic23FundamentalUnit = 1 := congrArg Subtype.val hu1
    have hsub_val : ∀ x : Subgroup.zpowers cubic23FundamentalUnit, (x : (𝓞 Cubic23Field)ˣ) = 1 := by
      intro x
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.2
      rw [← hn, hval1, one_zpow]
    have hsub : Subsingleton (Additive (Subgroup.zpowers cubic23FundamentalUnit)) :=
      ⟨fun a b ↦ Additive.toMul.injective
        (Subtype.ext ((hsub_val (Additive.toMul a)).trans (hsub_val (Additive.toMul b)).symm))⟩
    have hrank0 := Module.finrank_zero_of_subsingleton (R := ℤ)
      (M := Additive (Subgroup.zpowers cubic23FundamentalUnit))
    rw [hadm'.2.1, nrRealPlaces_cubic23Field] at hrank0
    exact one_ne_zero hrank0
  have hpos : ∀ S₀ : Finset (FinitePlace Cubic23Field),
      0 < approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ cubic23FundamentalUnit)) :=
    fun S₀ ↦ (approxAbsWeight_unitLogExp_pos_iff S₀ _).mpr ⟨(), hnot_tor⟩
  obtain ⟨w₀, hw₀_uniq⟩ := Fintype.card_eq_one_iff.mp nrRealPlaces_cubic23Field
  obtain ⟨w₁, hw₁_uniq⟩ := Fintype.card_eq_one_iff.mp nrComplexPlaces_cubic23Field
  have huniv_real : (Finset.univ : Finset { w : InfinitePlace Cubic23Field // w.IsReal }) = {w₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ w₀, fun w _ ↦ hw₀_uniq w⟩
  have huniv_comp :
      (Finset.univ : Finset { w : InfinitePlace Cubic23Field // w.IsComplex }) = {w₁} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ w₁, fun w _ ↦ hw₁_uniq w⟩
  refine ⟨nrRealPlaces_cubic23Field, nrComplexPlaces_cubic23Field, hadm, htp, hnot_tor,
    sum_fullLogMap cubic23FundamentalUnit,
    fun S₀ ↦ approxWeight_unitLogExp_const_eq_zero S₀ cubic23FundamentalUnit,
    hpos, ⟨w₀, fun S₀ ↦ ?_⟩⟩
  have hbridge := realLogProj_totallyPositive_approxAbsWeight S₀
    (fun _ : Unit ↦ cubic23FundamentalUnit) (fun _ ↦ htp)
  have hdecomp := hbridge.1
  have htrace := hbridge.2.2.2.2 ()
  rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton, huniv_real,
    Finset.sum_singleton, huniv_comp, Finset.sum_singleton] at hdecomp
  rw [huniv_real, Finset.sum_singleton, huniv_comp, Finset.sum_singleton] at htrace
  have hcomp_abs :
      2 * |Real.log (w₁.1 (cubic23FundamentalUnit : Cubic23Field))| =
        |realLogProj Cubic23Field (Additive.ofMul cubic23FundamentalUnit) w₀| := by
    have heq : 2 * Real.log (w₁.1 (cubic23FundamentalUnit : Cubic23Field)) =
        -realLogProj Cubic23Field (Additive.ofMul cubic23FundamentalUnit) w₀ := by
      linarith
    calc
      2 * |Real.log (w₁.1 (cubic23FundamentalUnit : Cubic23Field))|
          = |2| * |Real.log (w₁.1 (cubic23FundamentalUnit : Cubic23Field))| := by norm_num
      _ = |2 * Real.log (w₁.1 (cubic23FundamentalUnit : Cubic23Field))| := (abs_mul _ _).symm
      _ = |-realLogProj Cubic23Field (Additive.ofMul cubic23FundamentalUnit) w₀| := by rw [heq]
      _ = |realLogProj Cubic23Field (Additive.ofMul cubic23FundamentalUnit) w₀| := abs_neg _
  rw [hdecomp, hcomp_abs, two_mul]

/- **Degenerate torsion-unit witness**: `-1 : (𝓞 ℚ)ˣ` satisfies `-1 ≠ 1` yet both
`approxWeight S₀ (unitLogExp (fun _ : Unit ↦ (-1 : (𝓞 ℚ)ˣ)))` and
`approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ (-1 : (𝓞 ℚ)ˣ)))` vanish for every `S₀`, showing
that `0 < approxAbsWeight` isolates infinite-order units. -/
example :
    ∃ u : (𝓞 ℚ)ˣ,
      u ≠ 1 ∧
      u ∈ torsion ℚ ∧
      ∀ S₀ : Finset (FinitePlace ℚ),
        approxWeight S₀ (unitLogExp (fun _ : Unit ↦ u)) = 0 ∧
        approxAbsWeight S₀ (unitLogExp (fun _ : Unit ↦ u)) = 0 := by
  refine ⟨-1, ?_, ?_, fun S₀ ↦ ⟨approxWeight_unitLogExp_const_eq_zero S₀ (-1), ?_⟩⟩
  · intro h
    have hc := congrArg (fun x : (𝓞 ℚ)ˣ ↦ (x : ℚ)) h
    rw [NumberField.Units.coe_neg_one, NumberField.Units.coe_one] at hc
    norm_num at hc
  · rw [torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by norm_num⟩
  · rw [approxAbsWeight_unitLogExp_eq_zero_iff]
    intro _
    rw [torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by norm_num⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.RamifiedArtinUnitLogInterop
