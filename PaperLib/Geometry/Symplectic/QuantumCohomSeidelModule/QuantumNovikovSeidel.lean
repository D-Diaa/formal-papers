module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.RingTheory.NovikovSeries.Multiplication

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.NovikovSeries.LeadingTerm

/-!
# Graded Frobenius Poincaré Algebras, Novikov Quantum Cohomology, and Seidel Action

This module formalizes graded Frobenius Poincaré algebras, small quantum cohomology rings over
Novikov series, Frobenius invariance, the Seidel unit representation and module action, and
Novikov spectral valuations:

1. **Koszul signs and graded Frobenius Poincaré algebras**: `koszulSign` and
   `GradedFrobeniusPoincareAlgebra`, proving degree selection (`inv_metric_deg`) and graded
   symmetry (`inv_metric_graded_symm`) for the inverse Poincaré metric, plus classical cup
   products, dual bases, Casimir tensor, Euler class, and Novikov Poincaré pairings.
2. **Novikov quantum deformations and small quantum cohomology**: `NovikovQuantumDeformation` over
   `TauCeti.NovikovSeries`, `QuantumCohomRing D` (`Ring` and `Algebra`), WDVV associativity,
   graded commutativity, Frobenius invariance (`quantumStarProduct_frobeniusInvariant`), and the
   degree-zero classical limit.
3. **Seidel representation, Floer shift intertwining, and spectral valuation**:
   `SeidelRepresentation`, centrality and invertibility (`seidelElement_invertible_quantumUnit`),
   $\Lambda$-linear automorphisms, pairing invariance, `seidelModuleAction_floerShift_intertwine`,
   and `quantumSpectralVal` without zero-divisor assumptions, with `ℂℙ¹` and classical witnesses.
-/

public section

noncomputable section

namespace Geometry.QuantumCohomWDVVSeidel

open Finset Matrix TauCeti

universe u v w z

/-! ### 1. Koszul Sign Algebra -/

section KoszulSign
/-- Graded Koszul sign `(-1)^(d₁.natAbs * d₂.natAbs)` in a commutative ring `R`. -/
def koszulSign {R : Type u} [CommRing R] (d₁ d₂ : ℤ) : R := (-1 : R) ^ (d₁.natAbs * d₂.natAbs)
theorem koszulSign_def {R : Type u} [CommRing R] (d₁ d₂ : ℤ) :
    koszulSign (R := R) d₁ d₂ = (-1 : R) ^ (d₁.natAbs * d₂.natAbs) := by rfl
private theorem neg_one_pow_eq_of_even_iff {R : Type u} [CommRing R] {m n : ℕ}
    (h : Even m ↔ Even n) : (-1 : R) ^ m = (-1 : R) ^ n := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, (h.mp hm).neg_one_pow]
  · rw [hm.neg_one_pow,
      (Nat.not_even_iff_odd.mp fun hn => (Nat.not_even_iff_odd.mpr hm) (h.mpr hn)).neg_one_pow]
theorem koszulSign_comm {R : Type u} [CommRing R] (d₁ d₂ : ℤ) :
    koszulSign (R := R) d₁ d₂ = koszulSign d₂ d₁ := by simp only [koszulSign_def, Nat.mul_comm]
@[simp] theorem koszulSign_mul_self {R : Type u} [CommRing R] (d₁ d₂ : ℤ) :
    koszulSign (R := R) d₁ d₂ * koszulSign d₁ d₂ = 1 := by
  rw [koszulSign_def, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
theorem koszulSign_zero_left {R : Type u} [CommRing R] (d : ℤ) :
    koszulSign (R := R) 0 d = 1 := by simp [koszulSign_def]
theorem koszulSign_zero_right {R : Type u} [CommRing R] (d : ℤ) :
    koszulSign (R := R) d 0 = 1 := by simp [koszulSign_def]
@[simp] theorem koszulSign_neg_left {R : Type u} [CommRing R] (d₁ d₂ : ℤ) :
    koszulSign (R := R) (-d₁) d₂ = koszulSign d₁ d₂ := by simp [koszulSign_def]
@[simp] theorem koszulSign_neg_right {R : Type u} [CommRing R] (d₁ d₂ : ℤ) :
    koszulSign (R := R) d₁ (-d₂) = koszulSign d₁ d₂ := by simp [koszulSign_def]
@[simp] theorem koszulSign_even_left {R : Type u} [CommRing R] {d₁ : ℤ} (hd₁ : Even d₁) (d₂ : ℤ) :
    koszulSign (R := R) d₁ d₂ = 1 := by
  simpa [koszulSign_def] using ((Int.natAbs_even.mpr hd₁).mul_right d₂.natAbs).neg_one_pow
@[simp] theorem koszulSign_even_right {R : Type u} [CommRing R] (d₁ : ℤ) {d₂ : ℤ} (hd₂ : Even d₂) :
    koszulSign (R := R) d₁ d₂ = 1 := by rw [koszulSign_comm, koszulSign_even_left hd₂]
@[simp] theorem koszulSign_one_one {R : Type u} [CommRing R] :
    koszulSign (R := R) 1 1 = -1 := by simp [koszulSign_def]
theorem koszulSign_odd_odd {R : Type u} [CommRing R] {d₁ d₂ : ℤ} (h₁ : Odd d₁) (h₂ : Odd d₂) :
    koszulSign (R := R) d₁ d₂ = -1 := by
  simpa [koszulSign_def] using ((Int.natAbs_odd.mpr h₁).mul (Int.natAbs_odd.mpr h₂)).neg_one_pow
@[simp] theorem koszulSign_add_left {R : Type u} [CommRing R] (a b c : ℤ) :
    koszulSign (R := R) (a + b) c = koszulSign a c * koszulSign b c := by
  rw [koszulSign_def, koszulSign_def, koszulSign_def, ← pow_add]
  refine neg_one_pow_eq_of_even_iff ?_
  simp only [Nat.even_add, Nat.even_mul, Int.natAbs_even, Int.even_add]
  by_cases hc : Even c <;> simp [hc]
@[simp] theorem koszulSign_add_right {R : Type u} [CommRing R] (a b c : ℤ) :
    koszulSign (R := R) a (b + c) = koszulSign a b * koszulSign a c := by
  rw [koszulSign_comm, koszulSign_add_left, koszulSign_comm a b, koszulSign_comm a c]
theorem koszulSign_of_even_sum {R : Type u} [CommRing R] {a b : ℤ} (hab : Even (a + b)) (c : ℤ) :
    koszulSign (R := R) a c = koszulSign b c := by
  have h := koszulSign_even_left (R := R) hab c; rw [koszulSign_add_left] at h
  rw [← mul_one (koszulSign (R := R) a c), ← koszulSign_mul_self b c, ← mul_assoc, h, one_mul]
theorem koszulSign_of_even_sum_right {R : Type u} [CommRing R] (c : ℤ) {a b : ℤ}
    (hab : Even (a + b)) : koszulSign (R := R) c a = koszulSign c b := by
  rw [koszulSign_comm, koszulSign_of_even_sum hab c, koszulSign_comm]
theorem koszulSign_self {R : Type u} [CommRing R] (d : ℤ) :
    koszulSign (R := R) d d = (-1 : R) ^ d.natAbs := by
  rw [koszulSign_def]; exact neg_one_pow_eq_of_even_iff (by simp [Nat.even_mul])

end KoszulSign

/-! ### 2. Graded Frobenius Poincaré Algebras -/
/-- A **graded Frobenius Poincaré algebra** over a commutative ring `R` with finite homogeneous
basis `B`: packages integer degrees, an even top degree, a degree-zero unit index, a unimodular
graded-symmetric Poincaré metric with degree selection, and graded-commutative associative cup
product structure constants satisfying Frobenius compatibility. -/
structure GradedFrobeniusPoincareAlgebra (R : Type u) (B : Type v)
    [CommRing R] [Fintype B] [DecidableEq B] where
  /-- Integer cohomological degree of each basis element. -/
  deg : B → ℤ
  /-- Top degree of the Poincaré duality pairing. -/
  topDeg : ℤ
  /-- The top degree is even (as for closed oriented even-dimensional symplectic manifolds). -/
  even_topDeg : Even topDeg
  /-- Index of the multiplicative identity class. -/
  unitIdx : B
  /-- The unit class sits in degree zero. -/
  deg_unitIdx : deg unitIdx = 0
  /-- Poincaré pairing matrix in the basis `B`. -/
  metric : Matrix B B R
  /-- Nondegeneracy / unimodularity of the Poincaré metric over `R`. -/
  isUnit_det_metric : IsUnit metric.det
  /-- Graded symmetry of the Poincaré pairing. -/
  metric_graded_symm : ∀ i j, metric i j = koszulSign (deg i) (deg j) * metric j i
  /-- Degree conservation for the Poincaré pairing. -/
  metric_deg : ∀ i j, metric i j ≠ 0 → deg i + deg j = topDeg
  /-- Cup product structure constants `e_i ∪ e_j = ∑ k, cupCoeff i j k • e_k`. -/
  cupCoeff : B → B → B → R
  /-- Degree additivity for cup product structure constants. -/
  cupCoeff_deg : ∀ i j k, cupCoeff i j k ≠ 0 → deg i + deg j = deg k
  /-- Graded commutativity of the cup product. -/
  cupCoeff_comm : ∀ i j k, cupCoeff i j k = koszulSign (deg i) (deg j) * cupCoeff j i k
  /-- Associativity of the cup product in coordinates. -/
  cupCoeff_assoc : ∀ i j k l,
    ∑ m, cupCoeff i j m * cupCoeff m k l = ∑ m, cupCoeff i m l * cupCoeff j k m
  /-- Left unitality of `unitIdx` for the cup product. -/
  cupCoeff_unitIdx_left : ∀ j k, cupCoeff unitIdx j k = if j = k then 1 else 0
  /-- Frobenius compatibility between the cup product and the Poincaré metric. -/
  cupCoeff_frobenius : ∀ i j k,
    ∑ m, cupCoeff i j m * metric m k = ∑ m, metric i m * cupCoeff j k m
namespace GradedFrobeniusPoincareAlgebra
variable {R : Type u} {B : Type v} [CommRing R] [Fintype B] [DecidableEq B]
  (A : GradedFrobeniusPoincareAlgebra R B)
theorem metric_mul_inv : A.metric * A.metric⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A.metric A.isUnit_det_metric
theorem inv_mul_metric : A.metric⁻¹ * A.metric = 1 :=
  Matrix.nonsing_inv_mul A.metric A.isUnit_det_metric
theorem sum_metric_mul_inv (i j : B) :
    ∑ m, A.metric i m * A.metric⁻¹ m j = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun A.metric_mul_inv i) j
theorem sum_inv_mul_metric (i j : B) :
    ∑ m, A.metric⁻¹ i m * A.metric m j = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun A.inv_mul_metric i) j
theorem cupCoeff_unitIdx_right (j k : B) :
    A.cupCoeff j A.unitIdx k = if j = k then 1 else 0 := by
  rw [A.cupCoeff_comm, A.deg_unitIdx, koszulSign_zero_right, one_mul, A.cupCoeff_unitIdx_left]
/-- **Degree selection for the inverse Poincaré metric**: `A.metric⁻¹ m n ≠ 0` forces
`A.deg m + A.deg n = A.topDeg`. -/
theorem inv_metric_deg {m n : B} (h : A.metric⁻¹ m n ≠ 0) : A.deg m + A.deg n = A.topDeg := by
  let v : B → R := fun p => if A.deg p + A.deg n = A.topDeg then A.metric⁻¹ p n else 0
  have hv_mul : A.metric *ᵥ v = fun i => if i = n then 1 else 0 := by
    ext i; rw [Matrix.mulVec, dotProduct]
    by_cases hdeg : A.deg i = A.deg n
    · rw [Finset.sum_congr rfl fun p _ => ?_, A.sum_metric_mul_inv]
      by_cases hp : A.deg p + A.deg n = A.topDeg
      · simp [v, hp]
      · simp [v, hp, show A.metric i p = 0 from
          by_contradiction fun hne => hp (by have := A.metric_deg i p hne; omega)]
    · rw [Finset.sum_eq_zero fun p _ => ?_,
        ite_eq_right_iff.mpr fun heq => absurd (congrArg A.deg heq) hdeg]
      by_cases hp : A.deg p + A.deg n = A.topDeg
      · simp [show A.metric i p = 0 from
          by_contradiction fun hne => hdeg (by have := A.metric_deg i p hne; omega)]
      · simp [v, hp]
  have hv_eq : v = fun p => A.metric⁻¹ p n := funext fun p => by
    have hmv := congrFun (congrArg (A.metric⁻¹ *ᵥ ·) hv_mul) p
    rw [Matrix.mulVec_mulVec, A.inv_mul_metric, Matrix.one_mulVec] at hmv
    simpa [Matrix.mulVec, dotProduct] using hmv
  by_contra hne; exact h (by simpa [v, hne] using (congrFun hv_eq m).symm)
/-- **Graded symmetry of the inverse Poincaré metric**:
`A.metric⁻¹ m n = koszulSign (A.deg m) (A.deg n) * A.metric⁻¹ n m`. -/
theorem inv_metric_graded_symm (m n : B) :
    A.metric⁻¹ m n = koszulSign (A.deg m) (A.deg n) * A.metric⁻¹ n m := by
  let d : B → R := fun i => (-1 : R) ^ (A.deg i).natAbs
  let D : Matrix B B R := Matrix.diagonal d
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply, d, ← pow_add, ← two_mul, pow_mul]
  have hDM : D * A.metric = A.metricᵀ := by
    ext i j; rw [Matrix.diagonal_mul, Matrix.transpose_apply]
    by_cases hm : A.metric i j = 0
    · have hji : A.metric j i = 0 := by
        have hs := A.metric_graded_symm j i; rwa [hm, mul_zero] at hs
      rw [hm, hji, mul_zero]
    · have hpar : Even (A.deg i + A.deg j) := A.metric_deg i j hm ▸ A.even_topDeg
      rw [A.metric_graded_symm j i,
        koszulSign_of_even_sum (add_comm (A.deg i) (A.deg j) ▸ hpar) (A.deg i), koszulSign_self]
  have hinv_eq : A.metric⁻¹ᵀ = A.metric⁻¹ * D := by
    have hleft : A.metric⁻¹ᵀ * A.metricᵀ = 1 := by
      rw [← Matrix.transpose_mul, A.metric_mul_inv, Matrix.transpose_one]
    have hright : A.metricᵀ * (A.metric⁻¹ * D) = 1 := by
      rw [← hDM, Matrix.mul_assoc, ← Matrix.mul_assoc A.metric A.metric⁻¹, A.metric_mul_inv,
        Matrix.one_mul, hDD]
    rw [← Matrix.mul_one (A.metric⁻¹ᵀ), ← hright, ← Matrix.mul_assoc, hleft, Matrix.one_mul]
  have hnm := congrFun (congrFun hinv_eq n) m
  rw [Matrix.transpose_apply, Matrix.mul_diagonal] at hnm
  by_cases hzero : A.metric⁻¹ n m = 0
  · rw [hzero, zero_mul] at hnm; rw [hnm, hzero, mul_zero]
  · have hpar : Even (A.deg n + A.deg m) := A.inv_metric_deg hzero ▸ A.even_topDeg
    rw [hnm, koszulSign_of_even_sum_right (A.deg m) hpar, koszulSign_self, mul_comm]

end GradedFrobeniusPoincareAlgebra

section ClassicalStructures
variable {R : Type u} {B : Type v} [CommRing R] [Fintype B] [DecidableEq B]
private def bilinearPairing {S : Type*} [CommRing S] (W : B → B → S) :
    (B → S) →ₗ[S] (B → S) →ₗ[S] S where
  toFun x :=
    { toFun := fun y => ∑ i, ∑ j, x i * y j * W i j
      map_add' := fun _ _ => by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
  map_add' _ _ := LinearMap.ext fun _ => by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ => by
    simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
/-- **Classical Poincaré pairing** on `B → R` induced by `A.metric`. -/
def classicalPoincarePairing (A : GradedFrobeniusPoincareAlgebra R B) :
    (B → R) →ₗ[R] (B → R) →ₗ[R] R := bilinearPairing A.metric
theorem classicalPoincarePairing_apply (A : GradedFrobeniusPoincareAlgebra R B) (x y : B → R) :
    classicalPoincarePairing A x y = ∑ i, ∑ j, x i * y j * A.metric i j := by rfl
/-- **Classical cup product** on `B → R` induced by `A.cupCoeff`. -/
def classicalCupProduct (A : GradedFrobeniusPoincareAlgebra R B) :
    (B → R) →ₗ[R] (B → R) →ₗ[R] (B → R) where
  toFun x :=
    { toFun := fun y l => ∑ i, ∑ j, x i * y j * A.cupCoeff i j l
      map_add' := fun _ _ => funext fun _ => by simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => funext fun _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ => funext fun _ => by
    simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem classicalCupProduct_apply (A : GradedFrobeniusPoincareAlgebra R B) (x y : B → R) (l : B) :
    classicalCupProduct A x y l = ∑ i, ∑ j, x i * y j * A.cupCoeff i j l := by rfl
/-- **Dual basis** `{e^i}` relative to the Poincaré pairing: `dualBasis A i j = A.metric⁻¹ i j`. -/
def dualBasis (A : GradedFrobeniusPoincareAlgebra R B) (i : B) : B → R := fun j => A.metric⁻¹ i j
theorem dualBasis_apply (A : GradedFrobeniusPoincareAlgebra R B) (i j : B) :
    dualBasis A i j = A.metric⁻¹ i j := by rfl
theorem classicalPoincarePairing_dualBasis_basis (A : GradedFrobeniusPoincareAlgebra R B)
    (i j : B) :
    classicalPoincarePairing A (dualBasis A i) (Pi.single j 1) = if i = j then 1 else 0 := by
  rw [classicalPoincarePairing_apply]
  simp [Pi.single_apply, dualBasis_apply, ite_mul, mul_ite, A.sum_inv_mul_metric]
/-- **Poincaré Casimir tensor** `η⁻¹ : B → B → R`. -/
def casimirTensor (A : GradedFrobeniusPoincareAlgebra R B) : B → B → R := fun i j => A.metric⁻¹ i j
theorem casimirTensor_apply (A : GradedFrobeniusPoincareAlgebra R B) (i j : B) :
    casimirTensor A i j = A.metric⁻¹ i j := by rfl
/-- **Euler element** `∑ i, ∑ j, A.metric⁻¹ i j * A.cupCoeff i j l`. -/
def eulerElement (A : GradedFrobeniusPoincareAlgebra R B) : B → R :=
  fun l => ∑ i, ∑ j, A.metric⁻¹ i j * A.cupCoeff i j l
theorem eulerElement_apply (A : GradedFrobeniusPoincareAlgebra R B) (l : B) :
    eulerElement A l = ∑ i, ∑ j, A.metric⁻¹ i j * A.cupCoeff i j l := by rfl
theorem eulerElement_eq_sum_cup_dualBasis (A : GradedFrobeniusPoincareAlgebra R B) :
    eulerElement A = ∑ i, classicalCupProduct A (Pi.single i 1) (dualBasis A i) := by
  ext l; simp [eulerElement_apply, classicalCupProduct_apply, Pi.single_apply, dualBasis_apply,
    ite_mul]
/-- **Novikov-extended Poincaré pairing** on `B → NovikovSeries R H area`. -/
def novikovPoincarePairing (A : GradedFrobeniusPoincareAlgebra R B)
    {H : Type w} [AddCommGroup H] (area : H →+ ℝ) :
    (B → NovikovSeries R H area) →ₗ[NovikovSeries R H area]
      (B → NovikovSeries R H area) →ₗ[NovikovSeries R H area] NovikovSeries R H area :=
  bilinearPairing fun i j => NovikovSeries.single 0 (A.metric i j)
theorem novikovPoincarePairing_apply (A : GradedFrobeniusPoincareAlgebra R B)
    {H : Type w} [AddCommGroup H] (area : H →+ ℝ) (x y : B → NovikovSeries R H area) :
    novikovPoincarePairing A area x y =
      ∑ i, ∑ j, x i * y j * NovikovSeries.single 0 (A.metric i j) := by rfl

end ClassicalStructures

/-! ### 3. Novikov Quantum Deformations and Small Quantum Cohomology -/

section NovikovQuantumDeformation
/-- Construct a `NovikovSeries` from a coefficient family satisfying Novikov finiteness. -/
def gwSeriesOf {R : Type u} {B : Type v} [CommRing R] {H : Type w} [AddCommGroup H]
    (area : H →+ ℝ) (gw3 : H → B → B → B → R)
    (hfin : ∀ (C : ℝ) (i j k : B), {β : H | gw3 β i j k ≠ 0 ∧ area β < C}.Finite)
    (i j k : B) : NovikovSeries R H area where
  coeff β := gw3 β i j k
  finite_lt C := hfin C i j k
@[simp] theorem coeff_gwSeriesOf {R : Type u} {B : Type v} [CommRing R] {H : Type w}
    [AddCommGroup H] (area : H →+ ℝ) (gw3 : H → B → B → B → R)
    (hfin : ∀ (C : ℝ) (i j k : B), {β : H | gw3 β i j k ≠ 0 ∧ area β < C}.Finite)
    (i j k : B) (β : H) : (gwSeriesOf area gw3 hfin i j k).coeff β = gw3 β i j k := by rfl
/-- A **Novikov quantum deformation** of a graded Frobenius Poincaré algebra `A` along a curve-class
group `H` with symplectic area `area : H →+ ℝ` and first Chern number `chern : H →+ ℤ`. -/
structure NovikovQuantumDeformation
    {R : Type u} {B : Type v} [CommRing R] [Fintype B] [DecidableEq B]
    (A : GradedFrobeniusPoincareAlgebra R B) (H : Type w) [AddCommGroup H] [DecidableEq H]
    (area : H →+ ℝ) (chern : H →+ ℤ) where
  /-- Three-point genus-zero Gromov–Witten invariants. -/
  gw3 : H → B → B → B → R
  /-- Two-point genus-zero Gromov–Witten invariants. -/
  gw2 : H → B → B → R
  /-- Symplectic divisor pairing `∫_β e_i`. -/
  divisorPairing : B → H → R
  /-- Gromov compactness finiteness below every area cutoff. -/
  novikov_finite : ∀ (C : ℝ) (i j k : B), {β : H | gw3 β i j k ≠ 0 ∧ area β < C}.Finite
  /-- Energy nonnegativity: negative-area curve classes have vanishing invariants. -/
  gw3_zero_area_neg : ∀ β i j k, area β < 0 → gw3 β i j k = 0
  /-- Constant-map degree-zero evaluation recovers the classical triple cup product. -/
  gw3_zero_class : ∀ i j k, gw3 0 i j k = ∑ m, A.cupCoeff i j m * A.metric m k
  /-- Virtual dimension / degree selection for three-point invariants. -/
  gw3_deg : ∀ β i j k, gw3 β i j k ≠ 0 → A.deg i + A.deg j + A.deg k = A.topDeg + 2 * chern β
  /-- Graded symmetry in the first two insertions. -/
  gw3_symm_left : ∀ β i j k, gw3 β i j k = koszulSign (A.deg i) (A.deg j) * gw3 β j i k
  /-- Graded symmetry in the last two insertions. -/
  gw3_symm_right : ∀ β i j k, gw3 β i j k = koszulSign (A.deg j) (A.deg k) * gw3 β i k j
  /-- Fundamental-class axiom: non-constant curves with unit insertion vanish. -/
  gw3_unitIdx : ∀ β j k, β ≠ 0 → gw3 β A.unitIdx j k = 0
  /-- Divisor axiom for degree-two insertions in nonzero curve classes. -/
  gw3_divisor : ∀ β i j k, A.deg i = 2 → β ≠ 0 → gw3 β i j k = divisorPairing i β * gw2 β j k
  /-- Genus-zero WDVV boundary splitting equation on `gw3Series`. -/
  gw3_splitting : ∀ i j k l,
    ∑ m, ∑ n, gwSeriesOf area gw3 novikov_finite i j m *
        NovikovSeries.single 0 (A.metric⁻¹ m n) *
        gwSeriesOf area gw3 novikov_finite n k l =
      koszulSign (R := R) (A.deg j) (A.deg k) •
        ∑ m, ∑ n, gwSeriesOf area gw3 novikov_finite i k m *
          NovikovSeries.single 0 (A.metric⁻¹ m n) *
          gwSeriesOf area gw3 novikov_finite n j l
namespace NovikovQuantumDeformation
variable {R : Type u} {B : Type v} [CommRing R] [Fintype B] [DecidableEq B]
  {A : GradedFrobeniusPoincareAlgebra R B} {H : Type w} [AddCommGroup H] [DecidableEq H]
  {area : H →+ ℝ} {chern : H →+ ℤ} (D : NovikovQuantumDeformation A H area chern)
/-- Novikov generating series of three-point Gromov–Witten invariants `gw3Series D i j k`. -/
def gw3Series (i j k : B) : NovikovSeries R H area :=
  gwSeriesOf area D.gw3 D.novikov_finite i j k
@[simp] theorem coeff_gw3Series (i j k : B) (β : H) :
    (D.gw3Series i j k).coeff β = D.gw3 β i j k := by rfl
theorem gw3Series_symm_left (i j k : B) :
    D.gw3Series i j k = koszulSign (R := R) (A.deg i) (A.deg j) • D.gw3Series j i k := by
  ext β; rw [NovikovSeries.coeff_smul, smul_eq_mul, coeff_gw3Series, coeff_gw3Series]
  exact D.gw3_symm_left β i j k
theorem gw3Series_symm_right (i j k : B) :
    D.gw3Series i j k = koszulSign (R := R) (A.deg j) (A.deg k) • D.gw3Series i k j := by
  ext β; rw [NovikovSeries.coeff_smul, smul_eq_mul, coeff_gw3Series, coeff_gw3Series]
  exact D.gw3_symm_right β i j k
theorem gw3Series_unitIdx_left (j k : B) :
    D.gw3Series A.unitIdx j k = NovikovSeries.single 0 (A.metric j k) := by
  ext β; by_cases hβ : β = 0
  · subst hβ; simp [D.gw3_zero_class, A.cupCoeff_unitIdx_left, ite_mul]
  · rw [coeff_gw3Series, NovikovSeries.coeff_single_of_ne hβ, D.gw3_unitIdx β j k hβ]
theorem gw3Series_unitIdx_right (i k : B) :
    D.gw3Series i A.unitIdx k = NovikovSeries.single 0 (A.metric i k) := by
  rw [D.gw3Series_symm_left, A.deg_unitIdx, koszulSign_zero_right, one_smul,
    D.gw3Series_unitIdx_left]
theorem gw3Series_coeff_lt_zero (i j k : B) {β : H} (hβ : area β < 0) :
    (D.gw3Series i j k).coeff β = 0 := D.gw3_zero_area_neg β i j k hβ
theorem gw3Series_splitting (i j k l : B) :
    ∑ m, ∑ n, D.gw3Series i j m * NovikovSeries.single 0 (A.metric⁻¹ m n) * D.gw3Series n k l =
      koszulSign (R := R) (A.deg j) (A.deg k) •
        ∑ m, ∑ n, D.gw3Series i k m * NovikovSeries.single 0 (A.metric⁻¹ m n) *
          D.gw3Series n j l :=
  D.gw3_splitting i j k l

end NovikovQuantumDeformation
private theorem sum_single_zero {R : Type u} {H : Type w} [CommRing R] [AddCommGroup H]
    {area : H →+ ℝ} {ι : Type*} (s : Finset ι) (f : ι → R) :
    ∑ a ∈ s, NovikovSeries.single (N := area) (0 : H) (f a) =
      NovikovSeries.single 0 (∑ a ∈ s, f a) := by
  classical
  ext β; rw [NovikovSeries.coeff_sum]; by_cases hβ : β = 0 <;> simp [hβ]
private theorem sum_quantumStructureSeries_mul {R : Type u} {B : Type v} {H : Type w}
    [CommRing R] [Fintype B] [AddCommGroup H] {area : H →+ ℝ} (metricInv : Matrix B B R)
    (a : B → NovikovSeries R H area) (b : B → B → NovikovSeries R H area) (q : B) :
    ∑ n, (∑ m, a m * NovikovSeries.single 0 (metricInv m n)) *
        (∑ l, b n l * NovikovSeries.single 0 (metricInv l q)) =
      ∑ l, (∑ m, ∑ n, a m * NovikovSeries.single 0 (metricInv m n) * b n l) *
        NovikovSeries.single 0 (metricInv l q) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring

section QuantumCohomologyRing
variable {R : Type u} {B : Type v} [CommRing R] [Fintype B] [DecidableEq B]
  {A : GradedFrobeniusPoincareAlgebra R B} {H : Type w} [AddCommGroup H] [DecidableEq H]
  {area : H →+ ℝ} {chern : H →+ ℤ}
/-- **Small quantum cohomology** of a Novikov quantum deformation `D`: free module over
`NovikovSeries R H area` with basis `B` and quantum star product. -/
structure QuantumCohomRing (D : NovikovQuantumDeformation A H area chern) where
  /-- Coordinate function `B → NovikovSeries R H area` in the homogeneous basis `B`. -/
  toCoord : B → NovikovSeries R H area
variable {D : NovikovQuantumDeformation A H area chern}
@[ext] theorem QuantumCohomRing.ext {x y : QuantumCohomRing D}
    (h : ∀ i, x.toCoord i = y.toCoord i) : x = y := by cases x; cases y; congr 1; exact funext h
instance : Zero (QuantumCohomRing D) := ⟨⟨0⟩⟩
instance : Add (QuantumCohomRing D) := ⟨fun x y => ⟨x.toCoord + y.toCoord⟩⟩
instance : Neg (QuantumCohomRing D) := ⟨fun x => ⟨-x.toCoord⟩⟩
instance : Sub (QuantumCohomRing D) := ⟨fun x y => ⟨x.toCoord - y.toCoord⟩⟩
instance : SMul (NovikovSeries R H area) (QuantumCohomRing D) := ⟨fun c x => ⟨c • x.toCoord⟩⟩
instance : SMul R (QuantumCohomRing D) := ⟨fun r x => ⟨r • x.toCoord⟩⟩
instance : AddCommGroup (QuantumCohomRing D) where
  add_assoc _ _ _ := QuantumCohomRing.ext fun _ => add_assoc _ _ _
  zero_add _ := QuantumCohomRing.ext fun _ => zero_add _
  add_zero _ := QuantumCohomRing.ext fun _ => add_zero _
  neg_add_cancel _ := QuantumCohomRing.ext fun _ => neg_add_cancel _
  add_comm _ _ := QuantumCohomRing.ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := QuantumCohomRing.ext fun _ => sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
@[simp] theorem QuantumCohomRing.zero_toCoord (i : B) :
    (0 : QuantumCohomRing D).toCoord i = 0 := by rfl
@[simp] theorem QuantumCohomRing.add_toCoord (x y : QuantumCohomRing D) (i : B) :
    (x + y).toCoord i = x.toCoord i + y.toCoord i := by rfl
@[simp] theorem QuantumCohomRing.neg_toCoord (x : QuantumCohomRing D) (i : B) :
    (-x).toCoord i = -x.toCoord i := by rfl
@[simp] theorem QuantumCohomRing.sub_toCoord (x y : QuantumCohomRing D) (i : B) :
    (x - y).toCoord i = x.toCoord i - y.toCoord i := by rfl
@[simp] theorem QuantumCohomRing.smul_toCoord (c : NovikovSeries R H area)
    (x : QuantumCohomRing D) (i : B) : (c • x).toCoord i = c * x.toCoord i := by rfl
@[simp] theorem QuantumCohomRing.baseSMul_toCoord (r : R) (x : QuantumCohomRing D) (i : B) :
    (r • x).toCoord i = r • x.toCoord i := by rfl
instance : Module (NovikovSeries R H area) (QuantumCohomRing D) where
  one_smul _ := QuantumCohomRing.ext fun _ => by simp
  mul_smul _ _ _ := QuantumCohomRing.ext fun _ => by simp [mul_assoc]
  smul_zero _ := QuantumCohomRing.ext fun _ => by simp
  smul_add _ _ _ := QuantumCohomRing.ext fun _ => by simp [mul_add]
  add_smul _ _ _ := QuantumCohomRing.ext fun _ => by simp [add_mul]
  zero_smul _ := QuantumCohomRing.ext fun _ => by simp
instance : Module R (QuantumCohomRing D) where
  one_smul _ := QuantumCohomRing.ext fun _ => by simp
  mul_smul _ _ _ := QuantumCohomRing.ext fun _ => by simp [mul_smul]
  smul_zero _ := QuantumCohomRing.ext fun _ => by simp
  smul_add _ _ _ := QuantumCohomRing.ext fun _ => by simp [smul_add]
  add_smul _ _ _ := QuantumCohomRing.ext fun _ => by simp [add_smul]
  zero_smul _ := QuantumCohomRing.ext fun _ => by simp
instance : IsScalarTower R (NovikovSeries R H area) (QuantumCohomRing D) :=
  ⟨fun r c x => QuantumCohomRing.ext fun i => by
    simp [← NovikovSeries.single_zero_mul_eq_smul, mul_assoc]⟩
@[simp] theorem QuantumCohomRing.sum_toCoord {ι : Type*} (s : Finset ι)
    (f : ι → QuantumCohomRing D) (b : B) :
    (∑ a ∈ s, f a).toCoord b = ∑ a ∈ s, (f a).toCoord b :=
  map_sum (AddMonoidHom.mk ⟨fun x => x.toCoord b, zero_toCoord b⟩ fun x y => add_toCoord x y b) f s
/-- Homogeneous basis element `e_i` of `QuantumCohomRing D`. -/
def quantumBasis (D : NovikovQuantumDeformation A H area chern) (i : B) : QuantumCohomRing D :=
  ⟨fun j => if j = i then 1 else 0⟩
@[simp] theorem quantumBasis_toCoord (D : NovikovQuantumDeformation A H area chern) (i j : B) :
    (quantumBasis D i).toCoord j = if j = i then 1 else 0 := by rfl
theorem quantumCohomRing_eq_sum_basis (x : QuantumCohomRing D) :
    x = ∑ i, x.toCoord i • quantumBasis D i :=
  QuantumCohomRing.ext fun j => by simp [mul_ite]
/-- Quantum product structure series `∑ μ, D.gw3Series i j μ * single 0 (A.metric⁻¹ μ ν)`. -/
def quantumStructureSeries (D : NovikovQuantumDeformation A H area chern) (i j ν : B) :
    NovikovSeries R H area := ∑ μ, D.gw3Series i j μ * NovikovSeries.single 0 (A.metric⁻¹ μ ν)
theorem quantumStructureSeries_def (D : NovikovQuantumDeformation A H area chern) (i j ν : B) :
    quantumStructureSeries D i j ν =
      ∑ μ, D.gw3Series i j μ * NovikovSeries.single 0 (A.metric⁻¹ μ ν) := by rfl
/-- Quantum star product `a ⋆ b` on `QuantumCohomRing D`. -/
def quantumStarProduct (D : NovikovQuantumDeformation A H area chern)
    (a b : QuantumCohomRing D) : QuantumCohomRing D :=
  ⟨fun ν => ∑ i, ∑ j, a.toCoord i * b.toCoord j * quantumStructureSeries D i j ν⟩
theorem quantumStarProduct_toCoord (D : NovikovQuantumDeformation A H area chern)
    (a b : QuantumCohomRing D) (ν : B) :
    (quantumStarProduct D a b).toCoord ν =
      ∑ i, ∑ j, a.toCoord i * b.toCoord j * quantumStructureSeries D i j ν := by rfl
/-- Quantum Poincaré pairing `⟨a, b⟩ = ∑ i, ∑ j, a.toCoord i * b.toCoord j * single 0 (metric i j)`.
-/
def quantumPoincarePairing (D : NovikovQuantumDeformation A H area chern)
    (a b : QuantumCohomRing D) : NovikovSeries R H area :=
  ∑ i, ∑ j, a.toCoord i * b.toCoord j * NovikovSeries.single 0 (A.metric i j)
theorem quantumPoincarePairing_def (D : NovikovQuantumDeformation A H area chern)
    (a b : QuantumCohomRing D) :
    quantumPoincarePairing D a b =
      ∑ i, ∑ j, a.toCoord i * b.toCoord j * NovikovSeries.single 0 (A.metric i j) := by rfl
theorem quantumPoincarePairing_eq_novikov (D : NovikovQuantumDeformation A H area chern)
    (a b : QuantumCohomRing D) :
    quantumPoincarePairing D a b = novikovPoincarePairing A area a.toCoord b.toCoord := by rfl
@[simp] theorem quantumStarProduct_basis (D : NovikovQuantumDeformation A H area chern)
    (i j ν : B) :
    (quantumStarProduct D (quantumBasis D i) (quantumBasis D j)).toCoord ν =
      quantumStructureSeries D i j ν := by
  simp [quantumStarProduct_toCoord, mul_ite, ite_mul]
theorem quantumStructureSeries_comm (D : NovikovQuantumDeformation A H area chern) (i j ν : B) :
    quantumStructureSeries D i j ν =
      koszulSign (R := R) (A.deg i) (A.deg j) • quantumStructureSeries D j i ν := by
  simp only [quantumStructureSeries_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [D.gw3Series_symm_left i j μ, smul_mul_assoc]
/-- **Graded commutativity on basis classes** for the quantum star product. -/
theorem quantumStarProduct_basis_comm (D : NovikovQuantumDeformation A H area chern) (i j : B) :
    quantumStarProduct D (quantumBasis D i) (quantumBasis D j) =
      koszulSign (R := R) (A.deg i) (A.deg j) •
        quantumStarProduct D (quantumBasis D j) (quantumBasis D i) := by
  refine QuantumCohomRing.ext fun ν => ?_
  rw [quantumStarProduct_basis, QuantumCohomRing.baseSMul_toCoord, quantumStarProduct_basis,
    quantumStructureSeries_comm]
theorem quantumStructureSeries_unitIdx_left (D : NovikovQuantumDeformation A H area chern)
    (j ν : B) : quantumStructureSeries D A.unitIdx j ν = if j = ν then 1 else 0 := by
  simp only [quantumStructureSeries_def, D.gw3Series_unitIdx_left, NovikovSeries.single_mul_single,
    add_zero, sum_single_zero, A.sum_metric_mul_inv]
  split_ifs <;> simp
theorem quantumStructureSeries_unitIdx_right (D : NovikovQuantumDeformation A H area chern)
    (i ν : B) : quantumStructureSeries D i A.unitIdx ν = if i = ν then 1 else 0 := by
  rw [quantumStructureSeries_comm, A.deg_unitIdx, koszulSign_zero_right, one_smul,
    quantumStructureSeries_unitIdx_left]
private theorem quantumStructureSeries_even_parity_cancel
    (D : NovikovQuantumDeformation A H area chern) (i j k l : B) :
    ∑ m, ∑ n, D.gw3Series i j m * NovikovSeries.single 0 (A.metric⁻¹ m n) * D.gw3Series n k l =
      ∑ m, ∑ n, D.gw3Series j k m * NovikovSeries.single 0 (A.metric⁻¹ m n) *
        D.gw3Series i n l := by
  have h1 : ∑ m, ∑ n, D.gw3Series i j m * NovikovSeries.single 0 (A.metric⁻¹ m n) *
        D.gw3Series n k l = koszulSign (R := R) (A.deg i) (A.deg j) •
        ∑ m, ∑ n, D.gw3Series j i m * NovikovSeries.single 0 (A.metric⁻¹ m n) *
          D.gw3Series n k l := by
    simp only [Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
      rw [D.gw3Series_symm_left i j m, smul_mul_assoc, smul_mul_assoc]
  rw [h1, D.gw3Series_splitting j i k l, smul_smul]; simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [D.gw3Series_symm_left n i l, mul_smul_comm]; ext β
  rw [NovikovSeries.coeff_smul, NovikovSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
  by_cases hm : A.metric⁻¹ m n = 0
  · simp [hm]
  · by_cases hterm : (D.gw3Series j k m * NovikovSeries.single 0 (A.metric⁻¹ m n) *
        D.gw3Series i n l).coeff β = 0
    · simp [hterm]
    · obtain ⟨u, _, _, hu, _⟩ := NovikovSeries.exists_add_eq_of_coeff_mul_ne_zero hterm
      obtain ⟨β₁, _, _, hgw, _⟩ := NovikovSeries.exists_add_eq_of_coeff_mul_ne_zero hu
      have := A.inv_metric_deg hm; have := D.gw3_deg β₁ j k m hgw
      have hsum_even : Even (A.deg j + A.deg k + A.deg n) := by
        rw [show A.deg j + A.deg k + A.deg n =
          (A.topDeg + 2 * chern β₁) + (A.topDeg - 2 * A.deg m) by omega]
        exact (A.even_topDeg.add ⟨chern β₁, by ring⟩).add (A.even_topDeg.sub ⟨A.deg m, by ring⟩)
      rw [← mul_assoc, koszulSign_comm (A.deg n) (A.deg i), ← koszulSign_add_right,
        ← koszulSign_add_right, koszulSign_even_right (A.deg i) hsum_even, one_mul]
theorem quantumStarProduct_basis_assoc (D : NovikovQuantumDeformation A H area chern)
    (i j k : B) :
    quantumStarProduct D (quantumStarProduct D (quantumBasis D i) (quantumBasis D j))
        (quantumBasis D k) =
      quantumStarProduct D (quantumBasis D i)
        (quantumStarProduct D (quantumBasis D j) (quantumBasis D k)) := by
  refine QuantumCohomRing.ext fun q => ?_
  rw [quantumStarProduct_toCoord, quantumStarProduct_toCoord]
  have hL : ∑ a, ∑ b, (quantumStarProduct D (quantumBasis D i) (quantumBasis D j)).toCoord a *
      (quantumBasis D k).toCoord b * quantumStructureSeries D a b q =
      ∑ n, quantumStructureSeries D i j n * quantumStructureSeries D n k q := by
    simp [quantumStarProduct_basis, mul_ite, ite_mul]
  have hR : ∑ a, ∑ b, (quantumBasis D i).toCoord a *
      (quantumStarProduct D (quantumBasis D j) (quantumBasis D k)).toCoord b *
      quantumStructureSeries D a b q =
      ∑ n, quantumStructureSeries D j k n * quantumStructureSeries D i n q := by
    simp [quantumStarProduct_basis, ite_mul]
  rw [hL, hR]; simp only [quantumStructureSeries_def]
  rw [sum_quantumStructureSeries_mul A.metric⁻¹ (fun m => D.gw3Series i j m)
      (fun n l => D.gw3Series n k l) q,
    sum_quantumStructureSeries_mul A.metric⁻¹ (fun m => D.gw3Series j k m)
      (fun n l => D.gw3Series i n l) q]
  exact Finset.sum_congr rfl fun l _ => by rw [quantumStructureSeries_even_parity_cancel]
theorem quantumStarProduct_add_left (a₁ a₂ b : QuantumCohomRing D) :
    quantumStarProduct D (a₁ + a₂) b = quantumStarProduct D a₁ b + quantumStarProduct D a₂ b :=
  QuantumCohomRing.ext fun _ => by simp [quantumStarProduct_toCoord, add_mul, sum_add_distrib]
theorem quantumStarProduct_add_right (a b₁ b₂ : QuantumCohomRing D) :
    quantumStarProduct D a (b₁ + b₂) = quantumStarProduct D a b₁ + quantumStarProduct D a b₂ :=
  QuantumCohomRing.ext fun _ => by simp [quantumStarProduct_toCoord, mul_add, add_mul,
    sum_add_distrib]
theorem quantumStarProduct_smul_left (c : NovikovSeries R H area) (a b : QuantumCohomRing D) :
    quantumStarProduct D (c • a) b = c • quantumStarProduct D a b :=
  QuantumCohomRing.ext fun _ => by
    simp only [quantumStarProduct_toCoord, QuantumCohomRing.smul_toCoord, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem quantumStarProduct_smul_right (c : NovikovSeries R H area) (a b : QuantumCohomRing D) :
    quantumStarProduct D a (c • b) = c • quantumStarProduct D a b :=
  QuantumCohomRing.ext fun _ => by
    simp only [quantumStarProduct_toCoord, QuantumCohomRing.smul_toCoord, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem quantumStarProduct_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → QuantumCohomRing D) (b : QuantumCohomRing D) :
    quantumStarProduct D (∑ i ∈ s, f i) b = ∑ i ∈ s, quantumStarProduct D (f i) b :=
  map_sum (AddMonoidHom.mk ⟨fun x => quantumStarProduct D x b,
    QuantumCohomRing.ext fun _ => by simp [quantumStarProduct_toCoord]⟩
    fun x y => quantumStarProduct_add_left x y b) f s
private theorem quantumStarProduct_sum_right {ι : Type*} (a : QuantumCohomRing D)
    (s : Finset ι) (f : ι → QuantumCohomRing D) :
    quantumStarProduct D a (∑ i ∈ s, f i) = ∑ i ∈ s, quantumStarProduct D a (f i) :=
  map_sum (AddMonoidHom.mk ⟨fun y => quantumStarProduct D a y,
    QuantumCohomRing.ext fun _ => by simp [quantumStarProduct_toCoord]⟩
    fun y₁ y₂ => quantumStarProduct_add_right a y₁ y₂) f s
theorem quantumStarProduct_assoc (a b c : QuantumCohomRing D) :
    quantumStarProduct D (quantumStarProduct D a b) c =
      quantumStarProduct D a (quantumStarProduct D b c) := by
  rw [quantumCohomRing_eq_sum_basis a, quantumCohomRing_eq_sum_basis b,
    quantumCohomRing_eq_sum_basis c]
  simp only [quantumStarProduct_sum_left, quantumStarProduct_sum_right,
    quantumStarProduct_smul_left, quantumStarProduct_smul_right, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by
      rw [quantumStarProduct_basis_assoc, smul_smul, smul_smul, mul_assoc]
theorem quantumStarProduct_one_left (a : QuantumCohomRing D) :
    quantumStarProduct D (quantumBasis D A.unitIdx) a = a :=
  QuantumCohomRing.ext fun _ => by
    simp [quantumStarProduct_toCoord, ite_mul, quantumStructureSeries_unitIdx_left]
theorem quantumStarProduct_one_right (a : QuantumCohomRing D) :
    quantumStarProduct D a (quantumBasis D A.unitIdx) = a :=
  QuantumCohomRing.ext fun _ => by
    simp [quantumStarProduct_toCoord, mul_ite, quantumStructureSeries_unitIdx_right]
instance : One (QuantumCohomRing D) := ⟨quantumBasis D A.unitIdx⟩
instance : Mul (QuantumCohomRing D) := ⟨quantumStarProduct D⟩
@[simp] theorem QuantumCohomRing.one_toCoord (i : B) :
    (1 : QuantumCohomRing D).toCoord i = if i = A.unitIdx then 1 else 0 := by rfl
theorem QuantumCohomRing.one_eq_basis :
    (1 : QuantumCohomRing D) = quantumBasis D A.unitIdx := by rfl
theorem QuantumCohomRing.mul_def (a b : QuantumCohomRing D) :
    a * b = quantumStarProduct D a b := by rfl
instance : Ring (QuantumCohomRing D) where
  mul_assoc := quantumStarProduct_assoc
  one_mul := quantumStarProduct_one_left
  mul_one := quantumStarProduct_one_right
  left_distrib := quantumStarProduct_add_right
  right_distrib := quantumStarProduct_add_left
  zero_mul _ := QuantumCohomRing.ext fun _ => by
    simp [QuantumCohomRing.mul_def, quantumStarProduct_toCoord]
  mul_zero _ := QuantumCohomRing.ext fun _ => by
    simp [QuantumCohomRing.mul_def, quantumStarProduct_toCoord]
instance : Algebra (NovikovSeries R H area) (QuantumCohomRing D) where
  algebraMap := {
    toFun := fun c => c • 1, map_one' := one_smul _ _, map_zero' := zero_smul _ _,
    map_add' := fun c₁ c₂ => add_smul c₁ c₂ 1,
    map_mul' := fun c₁ c₂ => by
      rw [QuantumCohomRing.mul_def, quantumStarProduct_smul_left, quantumStarProduct_smul_right,
        QuantumCohomRing.one_eq_basis, quantumStarProduct_one_left, smul_smul] }
  commutes' c x := by
    change (c • 1) * x = x * (c • 1)
    rw [QuantumCohomRing.mul_def, QuantumCohomRing.mul_def, quantumStarProduct_smul_left,
      quantumStarProduct_smul_right, QuantumCohomRing.one_eq_basis, quantumStarProduct_one_left,
      quantumStarProduct_one_right]
  smul_def' c x := by
    change c • x = (c • 1) * x
    rw [QuantumCohomRing.mul_def, quantumStarProduct_smul_left, QuantumCohomRing.one_eq_basis,
      quantumStarProduct_one_left]
instance : IsScalarTower (NovikovSeries R H area) (QuantumCohomRing D) (QuantumCohomRing D) :=
  ⟨fun c x y => quantumStarProduct_smul_left c x y⟩
instance : SMulCommClass (NovikovSeries R H area) (QuantumCohomRing D) (QuantumCohomRing D) :=
  ⟨fun c x y => (quantumStarProduct_smul_right c x y).symm⟩
@[simp] theorem QuantumCohomRing.algebraMap_toCoord (c : NovikovSeries R H area) (i : B) :
    (algebraMap (NovikovSeries R H area) (QuantumCohomRing D) c).toCoord i =
      if i = A.unitIdx then c else 0 := by
  change (c • (1 : QuantumCohomRing D)).toCoord i = _; by_cases hi : i = A.unitIdx <;> simp [hi]
theorem quantumPoincarePairing_add_left (a₁ a₂ b : QuantumCohomRing D) :
    quantumPoincarePairing D (a₁ + a₂) b =
      quantumPoincarePairing D a₁ b + quantumPoincarePairing D a₂ b := by
  simp [quantumPoincarePairing_def, add_mul, Finset.sum_add_distrib]
theorem quantumPoincarePairing_add_right (a b₁ b₂ : QuantumCohomRing D) :
    quantumPoincarePairing D a (b₁ + b₂) =
      quantumPoincarePairing D a b₁ + quantumPoincarePairing D a b₂ := by
  simp [quantumPoincarePairing_def, mul_add, add_mul, Finset.sum_add_distrib]
theorem quantumPoincarePairing_smul_left (c : NovikovSeries R H area) (a b : QuantumCohomRing D) :
    quantumPoincarePairing D (c • a) b = c * quantumPoincarePairing D a b := by
  simp only [quantumPoincarePairing_def, QuantumCohomRing.smul_toCoord, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem quantumPoincarePairing_smul_right (c : NovikovSeries R H area) (a b : QuantumCohomRing D) :
    quantumPoincarePairing D a (c • b) = c * quantumPoincarePairing D a b := by
  simp only [quantumPoincarePairing_def, QuantumCohomRing.smul_toCoord, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem quantumPoincarePairing_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → QuantumCohomRing D) (b : QuantumCohomRing D) :
    quantumPoincarePairing D (∑ i ∈ s, f i) b = ∑ i ∈ s, quantumPoincarePairing D (f i) b :=
  map_sum (AddMonoidHom.mk ⟨fun x => quantumPoincarePairing D x b,
    by simp [quantumPoincarePairing_def]⟩ fun x y => quantumPoincarePairing_add_left x y b) f s
private theorem quantumPoincarePairing_sum_right {ι : Type*} (a : QuantumCohomRing D)
    (s : Finset ι) (f : ι → QuantumCohomRing D) :
    quantumPoincarePairing D a (∑ i ∈ s, f i) = ∑ i ∈ s, quantumPoincarePairing D a (f i) :=
  map_sum (AddMonoidHom.mk ⟨fun y => quantumPoincarePairing D a y,
    by simp [quantumPoincarePairing_def]⟩ fun y₁ y₂ => quantumPoincarePairing_add_right a y₁ y₂) f s
private theorem quantumPoincarePairing_basis_mul_left (i j k : B) :
    quantumPoincarePairing D (quantumBasis D i * quantumBasis D j) (quantumBasis D k) =
      D.gw3Series i j k := by
  rw [quantumPoincarePairing_def]
  simp only [QuantumCohomRing.mul_def, quantumStarProduct_basis, quantumBasis_toCoord, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    quantumStructureSeries_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (μ : B) : ∑ m, D.gw3Series i j μ * NovikovSeries.single 0 (A.metric⁻¹ μ m) *
      NovikovSeries.single 0 (A.metric m k) = if μ = k then D.gw3Series i j μ else 0 := by
    simp only [mul_assoc, ← Finset.mul_sum, NovikovSeries.single_mul_single, add_zero,
      sum_single_zero, A.sum_inv_mul_metric]
    by_cases hμ : μ = k <;> simp [hμ]
  simp_rw [hinner]; simp
private theorem quantumPoincarePairing_basis_mul_right (i j k : B) :
    quantumPoincarePairing D (quantumBasis D i) (quantumBasis D j * quantumBasis D k) =
      D.gw3Series i j k := by
  rw [quantumPoincarePairing_def, Finset.sum_comm]
  simp only [quantumBasis_toCoord, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, QuantumCohomRing.mul_def, quantumStarProduct_basis,
    quantumStructureSeries_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (μ : B) : ∑ n, D.gw3Series j k μ * NovikovSeries.single 0 (A.metric⁻¹ μ n) *
      NovikovSeries.single 0 (A.metric i n) =
      if i = μ then koszulSign (R := R) (A.deg μ) (A.deg μ) • D.gw3Series j k μ else 0 := by
    simp_rw [mul_assoc, NovikovSeries.single_mul_single, add_zero, mul_comm (A.metric⁻¹ μ _),
      ← Finset.mul_sum, sum_single_zero]
    have hcoeff : ∑ n, A.metric i n * A.metric⁻¹ μ n =
        koszulSign (R := R) (A.deg μ) (A.deg μ) * (if i = μ then 1 else 0) := by
      rw [← A.sum_metric_mul_inv i μ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_; rw [A.inv_metric_graded_symm μ n]
      by_cases hm : A.metric⁻¹ n μ = 0
      · simp [hm]
      · rw [koszulSign_of_even_sum_right (A.deg μ) (A.inv_metric_deg hm ▸ A.even_topDeg)]; ring
    rw [hcoeff]; by_cases hμ : i = μ <;>
      simp [hμ, mul_comm (D.gw3Series j k μ), NovikovSeries.single_zero_mul_eq_smul]
  simp_rw [hterm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ext β
  rw [NovikovSeries.coeff_smul, smul_eq_mul, NovikovQuantumDeformation.coeff_gw3Series,
    NovikovQuantumDeformation.coeff_gw3Series, D.gw3_symm_left β i j k, D.gw3_symm_right β j i k]
  by_cases hgw : D.gw3 β j k i = 0
  · simp [hgw]
  · have hpar : Even ((A.deg j + A.deg k) + A.deg i) :=
      D.gw3_deg β j k i hgw ▸ A.even_topDeg.add ⟨chern β, by ring⟩
    rw [← mul_assoc, ← koszulSign_add_right, koszulSign_of_even_sum_right (A.deg i) hpar]
/-- **Frobenius invariance of the quantum star product** with respect to `quantumPoincarePairing`:
`⟨a ⋆ b, c⟩ = ⟨a, b ⋆ c⟩` for all `a, b, c : QuantumCohomRing D`. -/
theorem quantumStarProduct_frobeniusInvariant
    (D : NovikovQuantumDeformation A H area chern) (a b c : QuantumCohomRing D) :
    quantumPoincarePairing D (quantumStarProduct D a b) c =
      quantumPoincarePairing D a (quantumStarProduct D b c) := by
  change quantumPoincarePairing D (a * b) c = quantumPoincarePairing D a (b * c)
  rw [quantumCohomRing_eq_sum_basis a, quantumCohomRing_eq_sum_basis b,
    quantumCohomRing_eq_sum_basis c]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    quantumPoincarePairing_sum_left, quantumPoincarePairing_sum_right,
    quantumPoincarePairing_smul_left, quantumPoincarePairing_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
    fun _ _ => by rw [quantumPoincarePairing_basis_mul_left, quantumPoincarePairing_basis_mul_right]
/-- **Classical limit** of quantum structure series at curve class `0`: recovers `A.cupCoeff`. -/
theorem quantumStructureSeries_coeff_zero (D : NovikovQuantumDeformation A H area chern)
    (i j l : B) : (quantumStructureSeries D i j l).coeff 0 = A.cupCoeff i j l := by
  rw [quantumStructureSeries_def, NovikovSeries.coeff_sum]
  simp only [NovikovSeries.coeff_mul_single_zero, NovikovQuantumDeformation.coeff_gw3Series,
    D.gw3_zero_class, Finset.sum_mul]; rw [Finset.sum_comm]
  have hinner (m : B) : ∑ μ, A.cupCoeff i j m * A.metric m μ * A.metric⁻¹ μ l =
      if m = l then A.cupCoeff i j m else 0 := by
    simp only [mul_assoc, ← Finset.mul_sum, A.sum_metric_mul_inv]
    by_cases hm : m = l <;> simp [hm]
  simp_rw [hinner]; simp
/-- Classical limit of the quantum product on elements embedded from `B → R` via `single 0`. -/
theorem quantumStarProduct_classical_coeff_zero (D : NovikovQuantumDeformation A H area chern)
    (x y : B → R) (l : B) :
    ((⟨fun i => NovikovSeries.single 0 (x i)⟩ *
      (⟨fun j => NovikovSeries.single 0 (y j)⟩ : QuantumCohomRing D)).toCoord l).coeff 0 =
      classicalCupProduct A x y l := by
  rw [QuantumCohomRing.mul_def, quantumStarProduct_toCoord, NovikovSeries.coeff_sum,
    classicalCupProduct_apply]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [NovikovSeries.coeff_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [NovikovSeries.single_mul_single, add_zero, NovikovSeries.coeff_single_zero_mul,
      quantumStructureSeries_coeff_zero]

end QuantumCohomologyRing

end NovikovQuantumDeformation

/-! ### 4. Novikov Spectral Valuation and Quantum Grading -/

section SpectralValuation
variable {R : Type u} {B : Type v} [CommRing R] [Fintype B] [DecidableEq B]
  {A : GradedFrobeniusPoincareAlgebra R B} {H : Type w} [AddCommGroup H] [DecidableEq H]
  {area : H →+ ℝ} {chern : H →+ ℤ}
private def spectralSupport (D : NovikovQuantumDeformation A H area chern)
    (x : QuantumCohomRing D) : Finset B :=
  @Finset.filter B (fun i => x.toCoord i ≠ 0) (Classical.decPred _) Finset.univ
private theorem mem_spectralSupport {D : NovikovQuantumDeformation A H area chern}
    {x : QuantumCohomRing D} {i : B} : i ∈ spectralSupport D x ↔ x.toCoord i ≠ 0 := by
  simp [spectralSupport]
/-- **Novikov spectral valuation** `quantumSpectralVal D x` on `QuantumCohomRing D`: the minimum of
the Novikov orders `(x.toCoord i).order` over all nonzero coordinates `i ∈ B`, and `0` when
`x = 0`. -/
def quantumSpectralVal (D : NovikovQuantumDeformation A H area chern)
    (x : QuantumCohomRing D) : ℝ :=
  let s := spectralSupport D x
  if h : s.Nonempty then
    (s.image fun i => (x.toCoord i).order).min' (Finset.image_nonempty.mpr h)
  else 0
@[simp] theorem quantumSpectralVal_zero (D : NovikovQuantumDeformation A H area chern) :
    quantumSpectralVal D (0 : QuantumCohomRing D) = 0 := by
  simp [quantumSpectralVal,
    show spectralSupport D (0 : QuantumCohomRing D) = ∅ by ext i; simp [mem_spectralSupport]]
theorem quantumSpectralVal_le_order (D : NovikovQuantumDeformation A H area chern)
    {x : QuantumCohomRing D} {i : B} (hi : x.toCoord i ≠ 0) :
    quantumSpectralVal D x ≤ (x.toCoord i).order := by
  have hs : (spectralSupport D x).Nonempty := ⟨i, mem_spectralSupport.mpr hi⟩
  simp only [quantumSpectralVal, hs, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_spectralSupport.mpr hi))
theorem exists_coord_eq_quantumSpectralVal (D : NovikovQuantumDeformation A H area chern)
    {x : QuantumCohomRing D} (hx : x ≠ 0) :
    ∃ i : B, x.toCoord i ≠ 0 ∧ (x.toCoord i).order = quantumSpectralVal D x := by
  have hs : (spectralSupport D x).Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact hx (QuantumCohomRing.ext fun j => by_contradiction fun hj =>
      Finset.notMem_empty j (hne ▸ mem_spectralSupport.mpr hj))
  obtain ⟨m, hm⟩ := Finset.mem_image.mp (Finset.min'_mem
    ((spectralSupport D x).image fun j => (x.toCoord j).order) (Finset.image_nonempty.mpr hs))
  exact ⟨m, mem_spectralSupport.mp hm.1, by simp only [quantumSpectralVal, hs, ↓reduceDIte, hm.2]⟩
@[simp] theorem quantumSpectralVal_one (D : NovikovQuantumDeformation A H area chern) :
    quantumSpectralVal D (1 : QuantumCohomRing D) = 0 := by
  by_cases h1 : (1 : QuantumCohomRing D) = 0
  · rw [h1, quantumSpectralVal_zero]
  · obtain ⟨i, hi, hord⟩ := exists_coord_eq_quantumSpectralVal D h1
    have hiu : i = A.unitIdx := by by_contra hne; apply hi; simp [hne]
    subst hiu
    have hne : (1 : R) ≠ 0 := fun h0 => hi <| by simp [NovikovSeries.one_def, h0]
    rw [← hord, QuantumCohomRing.one_toCoord]
    simp only [↓reduceIte, NovikovSeries.one_def, NovikovSeries.order_single hne, map_zero]
@[simp] theorem quantumSpectralVal_neg (D : NovikovQuantumDeformation A H area chern)
    (x : QuantumCohomRing D) : quantumSpectralVal D (-x) = quantumSpectralVal D x := by
  have hsupp : spectralSupport D (-x) = spectralSupport D x := by ext i; simp [mem_spectralSupport]
  simp only [quantumSpectralVal, hsupp, QuantumCohomRing.neg_toCoord, NovikovSeries.order_neg]
/-- **Ultrametric triangle inequality** for `quantumSpectralVal` when `x + y ≠ 0`. -/
theorem min_quantumSpectralVal_le_add (D : NovikovQuantumDeformation A H area chern)
    {x y : QuantumCohomRing D} (hxy : x + y ≠ 0) :
    min (quantumSpectralVal D x) (quantumSpectralVal D y) ≤ quantumSpectralVal D (x + y) := by
  obtain ⟨i, hi, hord⟩ := exists_coord_eq_quantumSpectralVal D hxy
  rw [← hord, QuantumCohomRing.add_toCoord]
  by_cases hx : x.toCoord i = 0
  · rw [hx, zero_add]
    exact min_le_of_right_le (quantumSpectralVal_le_order D fun hy0 => hi (by simp [hx, hy0]))
  · by_cases hy : y.toCoord i = 0
    · rw [hy, add_zero]; exact min_le_of_left_le (quantumSpectralVal_le_order D hx)
    · exact le_trans (min_le_min (quantumSpectralVal_le_order D hx)
        (quantumSpectralVal_le_order D hy))
          (NovikovSeries.min_order_le_order_add (by simpa using hi))
private theorem quantumStructureSeries_order_nonneg
    (D : NovikovQuantumDeformation A H area chern) {i j ν : B}
    (hs : quantumStructureSeries D i j ν ≠ 0) : 0 ≤ (quantumStructureSeries D i j ν).order := by
  rw [NovikovSeries.le_order_iff hs]; intro β hβ; rw [quantumStructureSeries_def,
    NovikovSeries.coeff_sum]
  exact Finset.sum_eq_zero fun μ _ => by
    rw [NovikovSeries.coeff_mul_single_zero, D.gw3Series_coeff_lt_zero i j μ hβ, zero_mul]
/-- **Multiplicative superadditivity** for `quantumSpectralVal` when `x * y ≠ 0`, proved
directly via `TauCeti.NovikovSeries.coeff_mul_eq_zero_of_lt_order_add` without needing
`[NoZeroDivisors R]`. -/
theorem quantumSpectralVal_add_le_mul (D : NovikovQuantumDeformation A H area chern)
    {x y : QuantumCohomRing D} (hxy : x * y ≠ 0) :
    quantumSpectralVal D x + quantumSpectralVal D y ≤ quantumSpectralVal D (x * y) := by
  obtain ⟨ν, hν, hord_xy⟩ := exists_coord_eq_quantumSpectralVal D hxy
  obtain ⟨β, hβ_ne, hβ_ord⟩ := NovikovSeries.exists_coeff_ne_zero_and_period_eq_order hν
  rw [← hord_xy, ← hβ_ord]
  rw [QuantumCohomRing.mul_def, quantumStarProduct_toCoord, NovikovSeries.coeff_sum] at hβ_ne
  obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ_ne
  rw [NovikovSeries.coeff_sum] at hi_ne
  obtain ⟨j, _, hij_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi_ne
  have hxy_ne : x.toCoord i * y.toCoord j ≠ 0 := fun h0 => hij_ne (by simp [h0])
  have hx_ne : x.toCoord i ≠ 0 := fun h0 => hxy_ne (by simp [h0])
  have hy_ne : y.toCoord j ≠ 0 := fun h0 => hxy_ne (by simp [h0])
  have hs_ne : quantumStructureSeries D i j ν ≠ 0 := fun h0 => hij_ne (by simp [h0])
  have hlt1 : (x.toCoord i * y.toCoord j).order + (quantumStructureSeries D i j ν).order ≤
      area β := by_contradiction fun hlt =>
    hij_ne (NovikovSeries.coeff_mul_eq_zero_of_lt_order_add (not_le.mp hlt))
  obtain ⟨δ, hδ_ne, hδ_ord⟩ := NovikovSeries.exists_coeff_ne_zero_and_period_eq_order hxy_ne
  have hlt2 : (x.toCoord i).order + (y.toCoord j).order ≤ area δ := by_contradiction fun hlt =>
    hδ_ne (NovikovSeries.coeff_mul_eq_zero_of_lt_order_add (not_le.mp hlt))
  have := quantumStructureSeries_order_nonneg D hs_ne
  have := quantumSpectralVal_le_order D hx_ne
  have := quantumSpectralVal_le_order D hy_ne; linarith
/-- An element `x : QuantumCohomRing D` is *quantum homogeneous* of total degree `d : ℤ` if every
nonzero `(b, β)`-component satisfies `A.deg b + 2 * chern β = d`. -/
def IsQuantumHomogeneous (D : NovikovQuantumDeformation A H area chern)
    (d : ℤ) (x : QuantumCohomRing D) : Prop :=
  ∀ b β, (x.toCoord b).coeff β ≠ 0 → A.deg b + 2 * chern β = d
theorem isQuantumHomogeneous_zero (D : NovikovQuantumDeformation A H area chern) (d : ℤ) :
    IsQuantumHomogeneous D d 0 := fun _ _ h => absurd (by simp) h
theorem isQuantumHomogeneous_one (D : NovikovQuantumDeformation A H area chern) :
    IsQuantumHomogeneous D 0 1 := fun b β h => by
  by_cases hb : b = A.unitIdx
  · subst hb
    have hβ : β = 0 := by_contra fun hne => h (by simp [NovikovSeries.coeff_one, hne])
    subst hβ; simp [A.deg_unitIdx]
  · exact absurd (by simp [hb]) h
theorem isQuantumHomogeneous_quantumBasis (D : NovikovQuantumDeformation A H area chern) (i : B) :
    IsQuantumHomogeneous D (A.deg i) (quantumBasis D i) := fun b β h => by
  by_cases hb : b = i
  · subst hb
    have hβ : β = 0 := by_contra fun hne => h (by simp [NovikovSeries.coeff_one, hne])
    subst hβ; simp
  · exact absurd (by simp [hb]) h
theorem isQuantumHomogeneous_smul_single {D : NovikovQuantumDeformation A H area chern}
    {d : ℤ} {x : QuantumCohomRing D} (hx : IsQuantumHomogeneous D d x) (γ : H) (r : R) :
    IsQuantumHomogeneous D (2 * chern γ + d) (NovikovSeries.single (N := area) γ r • x) :=
  fun b β h => by
    rw [QuantumCohomRing.smul_toCoord, NovikovSeries.coeff_single_mul] at h
    have hx' : (x.toCoord b).coeff (-γ + β) ≠ 0 := fun h0 => h (by simp [h0])
    have hdeg := hx b (-γ + β) hx'; rw [map_add, map_neg] at hdeg; linarith
/-- **Quantum degree additivity**: the quantum star product of homogeneous classes of total degrees
`d₁` and `d₂` is quantum homogeneous of total degree `d₁ + d₂`. -/
theorem isQuantumHomogeneous_mul {D : NovikovQuantumDeformation A H area chern}
    {d₁ d₂ : ℤ} {x y : QuantumCohomRing D}
    (hx : IsQuantumHomogeneous D d₁ x) (hy : IsQuantumHomogeneous D d₂ y) :
    IsQuantumHomogeneous D (d₁ + d₂) (x * y) := fun ν β hβ => by
  rw [QuantumCohomRing.mul_def, quantumStarProduct_toCoord, NovikovSeries.coeff_sum] at hβ
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  rw [NovikovSeries.coeff_sum] at hi
  obtain ⟨j, _, hij⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have hmem : β ∈ (x.toCoord i * y.toCoord j * quantumStructureSeries D i j ν).support :=
    NovikovSeries.mem_support.mpr hij
  obtain ⟨β₁₂, hβ₁₂, β₃, hβ₃, hsum1⟩ := NovikovSeries.support_mul_subset _ _ hmem
  obtain ⟨β₁, hβ₁, β₂, hβ₂, hsum2⟩ := NovikovSeries.support_mul_subset _ _ hβ₁₂
  rw [NovikovSeries.mem_support, quantumStructureSeries_def, NovikovSeries.coeff_sum] at hβ₃
  obtain ⟨μ, _, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ₃
  rw [NovikovSeries.coeff_mul_single_zero, NovikovQuantumDeformation.coeff_gw3Series] at hμ
  have h1 := hx i β₁ (NovikovSeries.mem_support.mp hβ₁)
  have h2 := hy j β₂ (NovikovSeries.mem_support.mp hβ₂)
  have h3 := D.gw3_deg β₃ i j μ (fun h0 => hμ (by simp [h0]))
  have hinv : A.metric⁻¹ μ ν ≠ 0 := fun h0 => hμ (by simp [h0])
  have h4 := A.inv_metric_deg hinv
  have hβeq : β = β₁ + β₂ + β₃ := by rw [← hsum1, ← hsum2]
  rw [hβeq, map_add, map_add]; linarith

end SpectralValuation

/-! ### 5. Seidel Representation, Module Action, Floer Intertwiner, and Spectral Bounds -/

section SeidelRepresentation
/-- **Seidel representation** for a group `G` acting on a Novikov quantum deformation `D`:
associates to each `g ∈ G` an invertible even-degree quantum class `seidelElem g`, coupled to
Maslov grading-shift (`seidelElem_deg`) and action-shift (`seidelElem_val_le_actionShift`)
group homomorphisms. -/
structure SeidelRepresentation
    {R : Type u} {B : Type v} [CommRing R] [Fintype B] [DecidableEq B]
    {A : GradedFrobeniusPoincareAlgebra R B} {H : Type w} [AddCommGroup H] [DecidableEq H]
    {area : H →+ ℝ} {chern : H →+ ℤ} (G : Type z) [Group G]
    (D : NovikovQuantumDeformation A H area chern) where
  /-- Seidel element `S(g) ∈ QH^*(M; Λ)` associated to `g ∈ G`. -/
  seidelElem : G → QuantumCohomRing D
  /-- Vertical Maslov/Chern degree-shift homomorphism `G →* Multiplicative ℤ`. -/
  maslovShift : G →* Multiplicative ℤ
  /-- Symplectic coupling-area action-shift homomorphism `G →* Multiplicative ℝ`. -/
  actionShift : G →* Multiplicative ℝ
  /-- The identity group element maps to the quantum unit `1`. -/
  seidelElem_one : seidelElem 1 = 1
  /-- Composition in `G` multiplies Seidel elements in `QuantumCohomRing D`. -/
  seidelElem_mul : ∀ g₁ g₂ : G, seidelElem (g₁ * g₂) = seidelElem g₁ * seidelElem g₂
  /-- Every Seidel element sits in even cohomological degree. -/
  seidelElem_even : ∀ g b, Odd (A.deg b) → (seidelElem g).toCoord b = 0
  /-- Total quantum grading coupling: `seidelElem g` is homogeneous of degree `maslovShift g`. -/
  seidelElem_deg : ∀ g, IsQuantumHomogeneous D (Multiplicative.toAdd (maslovShift g)) (seidelElem g)
  /-- Action-shift coupling: for `seidelElem g ≠ 0`, its spectral valuation is `≤ actionShift g`. -/
  seidelElem_val_le_actionShift : ∀ g, seidelElem g ≠ 0 →
    quantumSpectralVal D (seidelElem g) ≤ Multiplicative.toAdd (actionShift g)
variable {R : Type u} {B : Type v} [CommRing R] [Fintype B] [DecidableEq B]
  {A : GradedFrobeniusPoincareAlgebra R B} {H : Type w} [AddCommGroup H] [DecidableEq H]
  {area : H →+ ℝ} {chern : H →+ ℤ} {D : NovikovQuantumDeformation A H area chern}
  {G : Type z} [Group G]
private theorem quantumBasis_mul_comm_of_even {i j : B} (hi : Even (A.deg i)) :
    quantumBasis D i * quantumBasis D j = quantumBasis D j * quantumBasis D i := by
  simp only [QuantumCohomRing.mul_def]
  rw [quantumStarProduct_basis_comm, koszulSign_even_left hi, one_smul]
/-- **Centrality of Seidel elements**: since `S.seidelElem g` is supported in even degrees, it
commutes with every element of `QuantumCohomRing D`. -/
theorem SeidelRepresentation.seidelElem_comm (S : SeidelRepresentation G D)
    (g : G) (x : QuantumCohomRing D) : S.seidelElem g * x = x * S.seidelElem g := by
  have hbasis (b : B) : S.seidelElem g * quantumBasis D b = quantumBasis D b * S.seidelElem g := by
    conv_lhs => rw [quantumCohomRing_eq_sum_basis (S.seidelElem g)]
    conv_rhs => rw [quantumCohomRing_eq_sum_basis (S.seidelElem g)]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases heven : Even (A.deg i)
    · rw [quantumBasis_mul_comm_of_even heven]
    · simp [S.seidelElem_even g i (Int.not_even_iff_odd.mp heven)]
  rw [quantumCohomRing_eq_sum_basis x]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun b _ => by rw [hbasis b]
theorem SeidelRepresentation.seidelElem_mul_inv (S : SeidelRepresentation G D) (g : G) :
    S.seidelElem g * S.seidelElem g⁻¹ = 1 := by
  rw [← S.seidelElem_mul, mul_inv_cancel, S.seidelElem_one]
theorem SeidelRepresentation.seidelElem_inv_mul (S : SeidelRepresentation G D) (g : G) :
    S.seidelElem g⁻¹ * S.seidelElem g = 1 := by
  rw [← S.seidelElem_mul, inv_mul_cancel, S.seidelElem_one]
/-- **Seidel unit homomorphism** `G →* (QuantumCohomRing D)ˣ`. -/
def seidelUnitsHom (S : SeidelRepresentation G D) : G →* (QuantumCohomRing D)ˣ where
  toFun g := ⟨S.seidelElem g, S.seidelElem g⁻¹, S.seidelElem_mul_inv g, S.seidelElem_inv_mul g⟩
  map_one' := Units.ext S.seidelElem_one
  map_mul' g₁ g₂ := Units.ext (S.seidelElem_mul g₁ g₂)
@[simp] theorem seidelUnitsHom_val (S : SeidelRepresentation G D) (g : G) :
    ((seidelUnitsHom S g : (QuantumCohomRing D)ˣ) : QuantumCohomRing D) = S.seidelElem g := by rfl
@[simp] theorem seidelUnitsHom_inv_val (S : SeidelRepresentation G D) (g : G) :
    (((seidelUnitsHom S g)⁻¹ : (QuantumCohomRing D)ˣ) : QuantumCohomRing D) =
      S.seidelElem g⁻¹ := by rfl
/-- **Invertibility of Seidel elements**: every `S.seidelElem g` is a quantum cohomology unit. -/
theorem seidelElement_invertible_quantumUnit (S : SeidelRepresentation G D) (g : G) :
    IsUnit (S.seidelElem g) := ⟨seidelUnitsHom S g, rfl⟩
/-- `Λ`-linear Seidel action `x ↦ S.seidelElem g * x` on `QuantumCohomRing D`. -/
def seidelModuleAction (S : SeidelRepresentation G D) (g : G) :
    QuantumCohomRing D →ₗ[NovikovSeries R H area] QuantumCohomRing D where
  toFun x := S.seidelElem g * x
  map_add' _ _ := mul_add _ _ _
  map_smul' c x := mul_smul_comm c (S.seidelElem g) x
@[simp] theorem seidelModuleAction_apply (S : SeidelRepresentation G D) (g : G)
    (x : QuantumCohomRing D) : seidelModuleAction S g x = S.seidelElem g * x := by rfl
/-- Exact Maslov degree shift of `seidelModuleAction S g` on homogeneous quantum classes. -/
theorem seidelModuleAction_isQuantumHomogeneous (S : SeidelRepresentation G D)
    (g : G) {d : ℤ} {x : QuantumCohomRing D} (hx : IsQuantumHomogeneous D d x) :
    IsQuantumHomogeneous D (Multiplicative.toAdd (S.maslovShift g) + d)
      (seidelModuleAction S g x) :=
  isQuantumHomogeneous_mul (S.seidelElem_deg g) hx
/-- `Λ`-linear automorphism `seidelModuleActionEquiv S g` induced by `S.seidelElem g`. -/
def seidelModuleActionEquiv (S : SeidelRepresentation G D) (g : G) :
    QuantumCohomRing D ≃ₗ[NovikovSeries R H area] QuantumCohomRing D where
  toLinearMap := seidelModuleAction S g
  invFun x := S.seidelElem g⁻¹ * x
  left_inv x := by simp [← mul_assoc, S.seidelElem_inv_mul]
  right_inv x := by simp [← mul_assoc, S.seidelElem_mul_inv]
@[simp] theorem seidelModuleActionEquiv_apply (S : SeidelRepresentation G D) (g : G)
    (x : QuantumCohomRing D) : seidelModuleActionEquiv S g x = S.seidelElem g * x := by rfl
@[simp] theorem seidelModuleActionEquiv_symm_apply (S : SeidelRepresentation G D) (g : G)
    (x : QuantumCohomRing D) : (seidelModuleActionEquiv S g).symm x = S.seidelElem g⁻¹ * x := by rfl
theorem seidelModuleActionEquiv_mul (S : SeidelRepresentation G D) (g₁ g₂ : G)
    (x : QuantumCohomRing D) :
    seidelModuleActionEquiv S (g₁ * g₂) x =
      seidelModuleActionEquiv S g₁ (seidelModuleActionEquiv S g₂ x) := by
  simp only [seidelModuleActionEquiv_apply, S.seidelElem_mul, mul_assoc]
/-- Self-adjointness of `seidelModuleAction S g` with respect to `quantumPoincarePairing D`. -/
theorem quantumPoincarePairing_seidelModuleAction_adjoint (S : SeidelRepresentation G D)
    (g : G) (x y : QuantumCohomRing D) :
    quantumPoincarePairing D (seidelModuleAction S g x) y =
      quantumPoincarePairing D x (seidelModuleAction S g y) := by
  simp only [seidelModuleAction_apply, S.seidelElem_comm g x]
  exact quantumStarProduct_frobeniusInvariant D x (S.seidelElem g) y
/-- Pairing invariance of the Seidel representation under `(g, g⁻¹)`. -/
theorem quantumPoincarePairing_seidelModuleAction_inv (S : SeidelRepresentation G D)
    (g : G) (x y : QuantumCohomRing D) :
    quantumPoincarePairing D (seidelModuleAction S g x) (seidelModuleAction S g⁻¹ y) =
      quantumPoincarePairing D x y := by
  rw [quantumPoincarePairing_seidelModuleAction_adjoint]
  simp only [seidelModuleAction_apply, ← mul_assoc, S.seidelElem_mul_inv, one_mul]
/-- Independent `Λ`-linear Seidel shift automorphism `m ↦ S.seidelElem g • m` on any
`QuantumCohomRing D`-module `M_F` with compatible `Λ`-scalar tower (such as a Hamiltonian Floer
cohomology module). -/
def seidelFloerShiftEquiv (S : SeidelRepresentation G D)
    (M_F : Type*) [AddCommGroup M_F] [Module (NovikovSeries R H area) M_F]
    [Module (QuantumCohomRing D) M_F]
    [IsScalarTower (NovikovSeries R H area) (QuantumCohomRing D) M_F] (g : G) :
    M_F ≃ₗ[NovikovSeries R H area] M_F where
  toFun m := S.seidelElem g • m
  invFun m := S.seidelElem g⁻¹ • m
  left_inv m := by dsimp only; rw [← mul_smul, S.seidelElem_inv_mul, one_smul]
  right_inv m := by dsimp only; rw [← mul_smul, S.seidelElem_mul_inv, one_smul]
  map_add' _ _ := smul_add _ _ _
  map_smul' c m := by
    rw [RingHom.id_apply, ← smul_one_smul (QuantumCohomRing D) c m, smul_smul, mul_smul_comm,
      mul_one, smul_assoc]
@[simp] theorem seidelFloerShiftEquiv_apply (S : SeidelRepresentation G D)
    {M_F : Type*} [AddCommGroup M_F] [Module (NovikovSeries R H area) M_F]
    [Module (QuantumCohomRing D) M_F]
    [IsScalarTower (NovikovSeries R H area) (QuantumCohomRing D) M_F] (g : G) (m : M_F) :
    seidelFloerShiftEquiv S M_F g m = S.seidelElem g • m := by rfl
theorem seidelFloerShiftEquiv_one (S : SeidelRepresentation G D)
    {M_F : Type*} [AddCommGroup M_F] [Module (NovikovSeries R H area) M_F]
    [Module (QuantumCohomRing D) M_F]
    [IsScalarTower (NovikovSeries R H area) (QuantumCohomRing D) M_F] (m : M_F) :
    seidelFloerShiftEquiv S M_F 1 m = m := by simp [S.seidelElem_one]
theorem seidelFloerShiftEquiv_mul (S : SeidelRepresentation G D)
    {M_F : Type*} [AddCommGroup M_F] [Module (NovikovSeries R H area) M_F]
    [Module (QuantumCohomRing D) M_F]
    [IsScalarTower (NovikovSeries R H area) (QuantumCohomRing D) M_F] (g₁ g₂ : G) (m : M_F) :
    seidelFloerShiftEquiv S M_F (g₁ * g₂) m =
      seidelFloerShiftEquiv S M_F g₁ (seidelFloerShiftEquiv S M_F g₂ m) := by
  simp [S.seidelElem_mul, mul_smul]
/-- **Floer-shift intertwining and Maslov grading theorem**: for any `QuantumCohomRing D`-linear
PSS map `Ψ : QuantumCohomRing D →ₗ[QuantumCohomRing D] M_F`, the independent Floer shift
`seidelFloerShiftEquiv S M_F g` intertwines `seidelModuleAction S g` equivariantly over `Λ`, while
shifting the total quantum degree of every homogeneous class `x` by `S.maslovShift g`. -/
theorem seidelModuleAction_floerShift_intertwine (S : SeidelRepresentation G D)
    {M_F : Type*} [AddCommGroup M_F] [Module (NovikovSeries R H area) M_F]
    [Module (QuantumCohomRing D) M_F]
    [IsScalarTower (NovikovSeries R H area) (QuantumCohomRing D) M_F]
    (Ψ : QuantumCohomRing D →ₗ[QuantumCohomRing D] M_F)
    (g : G) (c : NovikovSeries R H area) {d : ℤ} {x : QuantumCohomRing D}
    (hx : IsQuantumHomogeneous D d x) :
    seidelFloerShiftEquiv S M_F g (c • Ψ x) = c • Ψ (seidelModuleAction S g x) ∧
      IsQuantumHomogeneous D (Multiplicative.toAdd (S.maslovShift g) + d)
        (seidelModuleAction S g x) := by
  refine ⟨?_, seidelModuleAction_isQuantumHomogeneous S g hx⟩
  rw [map_smul, seidelFloerShiftEquiv_apply, ← Ψ.map_smul, smul_eq_mul, seidelModuleAction_apply]
theorem seidelModuleAction_floerShift_intertwine_apply (S : SeidelRepresentation G D)
    {M_F : Type*} [AddCommGroup M_F] [Module (NovikovSeries R H area) M_F]
    [Module (QuantumCohomRing D) M_F]
    [IsScalarTower (NovikovSeries R H area) (QuantumCohomRing D) M_F]
    (Ψ : QuantumCohomRing D →ₗ[QuantumCohomRing D] M_F) (g : G) (x : QuantumCohomRing D) :
    seidelFloerShiftEquiv S M_F g (Ψ x) = Ψ (seidelModuleAction S g x) := by
  rw [seidelFloerShiftEquiv_apply, ← Ψ.map_smul, smul_eq_mul, seidelModuleAction_apply]
/-- **Seidel valuation bound**: `val(S g) + val(S g⁻¹) ≤ 0`. -/
theorem quantumSpectralVal_seidel_inv_bound
    (D : NovikovQuantumDeformation A H area chern) (S : SeidelRepresentation G D) (g : G) :
    quantumSpectralVal D (S.seidelElem g) + quantumSpectralVal D (S.seidelElem g⁻¹) ≤ 0 := by
  by_cases h1 : (1 : QuantumCohomRing D) = 0
  · simp [show S.seidelElem g = 0 by rw [← mul_one (S.seidelElem g), h1, mul_zero],
      show S.seidelElem g⁻¹ = 0 by rw [← mul_one (S.seidelElem g⁻¹), h1, mul_zero]]
  · have hmul : S.seidelElem g * S.seidelElem g⁻¹ ≠ 0 := by rwa [S.seidelElem_mul_inv]
    have hle := quantumSpectralVal_add_le_mul D hmul
    rwa [S.seidelElem_mul_inv, quantumSpectralVal_one] at hle
/-- **Seidel action-shift spectral sandwich**: whenever `1 ≠ 0`, `actionShift g` is sandwiched
between `val(S g)` and `-val(S g⁻¹)`. -/
theorem SeidelRepresentation.actionShift_bounds (S : SeidelRepresentation G D) (g : G)
    (h1 : (1 : QuantumCohomRing D) ≠ 0) :
    quantumSpectralVal D (S.seidelElem g) ≤ Multiplicative.toAdd (S.actionShift g) ∧
      Multiplicative.toAdd (S.actionShift g) ≤ -quantumSpectralVal D (S.seidelElem g⁻¹) := by
  have hg : S.seidelElem g ≠ 0 := fun h0 => h1 (by rw [← S.seidelElem_mul_inv g, h0, zero_mul])
  have hgi : S.seidelElem g⁻¹ ≠ 0 := fun h0 => h1 (by rw [← S.seidelElem_inv_mul g, h0, zero_mul])
  have hle1 := S.seidelElem_val_le_actionShift g hg
  have hle2 := S.seidelElem_val_le_actionShift g⁻¹ hgi
  rw [map_inv, toAdd_inv] at hle2; exact ⟨hle1, by linarith⟩
/-- **Two-sided Seidel spectral shift bounds** for any nonzero `x : QuantumCohomRing D`. -/
theorem quantumSpectralVal_seidel_shift_bounds
    (D : NovikovQuantumDeformation A H area chern) (S : SeidelRepresentation G D) (g : G)
    {x : QuantumCohomRing D} (hx : x ≠ 0) :
    quantumSpectralVal D (S.seidelElem g) ≤
        quantumSpectralVal D (S.seidelElem g * x) - quantumSpectralVal D x ∧
      quantumSpectralVal D (S.seidelElem g * x) - quantumSpectralVal D x ≤
        -quantumSpectralVal D (S.seidelElem g⁻¹) := by
  have hsgx : S.seidelElem g * x ≠ 0 := fun h0 => hx <| by
    rw [← one_mul x, ← S.seidelElem_inv_mul g, mul_assoc, h0, mul_zero]
  have h1 := quantumSpectralVal_add_le_mul D hsgx
  have hmul2 : S.seidelElem g⁻¹ * (S.seidelElem g * x) ≠ 0 := by
    rwa [← mul_assoc, S.seidelElem_inv_mul, one_mul]
  have h2 := quantumSpectralVal_add_le_mul D hmul2
  rw [← mul_assoc, S.seidelElem_inv_mul, one_mul] at h2; exact ⟨by linarith, by linarith⟩
end SeidelRepresentation

/-! ### 6. Concrete Non-Vacuity Witnesses (`ℂℙ¹` and Classical Deformations) -/

section CP1Witness
/-- Graded Frobenius Poincaré algebra of the complex projective line `ℂℙ¹` (`B = Fin 2`). -/
def cp1GradedFrobenius (R : Type u) [CommRing R] :
    GradedFrobeniusPoincareAlgebra R (Fin 2) where
  deg := ![0, 2]
  topDeg := 2
  even_topDeg := ⟨1, rfl⟩
  unitIdx := 0
  deg_unitIdx := rfl
  metric := !![0, 1; 1, 0]
  isUnit_det_metric := by
    rw [show (!![0, (1 : R); 1, 0]).det = -1 by simp [Matrix.det_fin_two]]; exact isUnit_one.neg
  metric_graded_symm i j := by fin_cases i <;> fin_cases j <;> simp
  metric_deg i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢
  cupCoeff i j k := if (i = 0 ∧ j = k) ∨ (j = 0 ∧ i = k) then 1 else 0
  cupCoeff_deg i j k h := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢
  cupCoeff_comm i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  cupCoeff_assoc i j k l := by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
  cupCoeff_unitIdx_left j k := by fin_cases j <;> fin_cases k <;> simp
  cupCoeff_frobenius i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
private theorem cp1GradedFrobenius_metric_inv (R : Type u) [CommRing R] :
    (cp1GradedFrobenius R).metric⁻¹ = !![0, (1 : R); 1, 0] := by
  refine Matrix.inv_eq_right_inv ?_; ext i j
  fin_cases i <;> fin_cases j <;> simp [cp1GradedFrobenius, Matrix.mul_apply, Fin.sum_univ_two]
/-- On `ℂℙ¹`, the Euler element equals `2 • [pt]`. -/
theorem cp1GradedFrobenius_eulerElement (R : Type u) [CommRing R] :
    eulerElement (cp1GradedFrobenius R) = Pi.single (1 : Fin 2) (2 : R) := by
  ext l; rw [eulerElement_apply, cp1GradedFrobenius_metric_inv]
  fin_cases l <;> simp [cp1GradedFrobenius, one_add_one_eq_two]
private def cp1GW3 (R : Type u) [CommRing R] (β : ℤ) (i j k : Fin 2) : R :=
  if β = 0 then (if i.val + j.val + k.val = 1 then 1 else 0)
  else if β = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 then 1 else 0
private theorem cp1GW3Series_eq (R : Type u) [CommRing R]
    (hfin : ∀ (C : ℝ) (i j k : Fin 2),
      {β : ℤ | cp1GW3 R β i j k ≠ 0 ∧ Int.castAddHom ℝ β < C}.Finite) (i j k : Fin 2) :
    gwSeriesOf (Int.castAddHom ℝ) (cp1GW3 R) hfin i j k =
      if i = 1 ∧ j = 1 ∧ k = 1 then NovikovSeries.single 1 1
      else if i.val + j.val + k.val = 1 then NovikovSeries.single 0 1 else 0 := by
  ext β; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (by_cases h0 : β = 0 <;> by_cases h1 : β = 1 <;> simp [gwSeriesOf, cp1GW3, h0, h1])
/-- Novikov quantum deformation of `ℂℙ¹` over `H = ℤ` with `area β = β` and `chern β = 2 * β`. -/
def cp1QuantumDeformation (R : Type u) [CommRing R] :
    NovikovQuantumDeformation (cp1GradedFrobenius R) ℤ
      (Int.castAddHom ℝ) (2 • AddMonoidHom.id ℤ) where
  gw3 := cp1GW3 R
  gw2 β j k := if β = 1 ∧ j = 1 ∧ k = 1 then 1 else 0
  divisorPairing i β := if i = 1 then (β : R) else 0
  novikov_finite C i j k := ({(0 : ℤ), 1} : Set ℤ).toFinite.subset fun β hβ => by
    by_contra h01; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h01
    push Not at h01; exact hβ.1 (by simp [cp1GW3, h01.1, h01.2])
  gw3_zero_area_neg β i j k hβ := by
    have hlt : β < 0 := by simpa using hβ
    simp [cp1GW3, ne_of_lt hlt, ne_of_lt (lt_trans hlt one_pos)]
  gw3_zero_class i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cp1GW3, cp1GradedFrobenius]
  gw3_deg β i j k h := by
    by_cases h0 : β = 0
    · subst h0; fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [cp1GW3, cp1GradedFrobenius] at h ⊢
    · have h1 : β = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by
        by_contra hc; exact h (by simp [cp1GW3, h0, hc])
      rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; simp [cp1GradedFrobenius]
  gw3_symm_left β i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cp1GW3, cp1GradedFrobenius]
  gw3_symm_right β i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cp1GW3, cp1GradedFrobenius]
  gw3_unitIdx β j k hβ := by simp [cp1GW3, cp1GradedFrobenius, hβ]
  gw3_divisor β i j k hdeg hβ := by
    have hi : i = 1 := by fin_cases i <;> simp_all [cp1GradedFrobenius]
    subst hi; by_cases h1 : β = 1 <;> simp [cp1GW3, hβ, h1]
  gw3_splitting i j k l := by
    rw [show koszulSign (R := R) ((cp1GradedFrobenius R).deg j) ((cp1GradedFrobenius R).deg k) =
        1 by fin_cases j <;> fin_cases k <;> simp [cp1GradedFrobenius], one_smul]
    simp only [Fin.sum_univ_two, cp1GradedFrobenius_metric_inv, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, NovikovSeries.single_zero, mul_zero, zero_mul,
      add_zero, zero_add, NovikovSeries.single_zero_one, mul_one, cp1GW3Series_eq]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
private theorem cp1Point_sq (R : Type u) [CommRing R] :
    quantumBasis (cp1QuantumDeformation R) 1 * quantumBasis (cp1QuantumDeformation R) 1 =
      NovikovSeries.single (N := Int.castAddHom ℝ) 1 (1 : R) • 1 := by
  refine QuantumCohomRing.ext fun ν => ?_
  rw [QuantumCohomRing.mul_def, quantumStarProduct_basis, quantumStructureSeries_def,
    cp1GradedFrobenius_metric_inv, QuantumCohomRing.smul_toCoord, QuantumCohomRing.one_toCoord]
  fin_cases ν <;> simp [Fin.sum_univ_two, NovikovQuantumDeformation.gw3Series,
    cp1QuantumDeformation, cp1GradedFrobenius, cp1GW3Series_eq]
/-- Point class `[pt]` in `QuantumCohomRing (cp1QuantumDeformation R)` as a unit with inverse
`q⁻¹ • [pt]`. -/
def cp1PointUnit (R : Type u) [CommRing R] :
    (QuantumCohomRing (cp1QuantumDeformation R))ˣ where
  val := quantumBasis (cp1QuantumDeformation R) 1
  inv := NovikovSeries.single (N := Int.castAddHom ℝ) (-1) (1 : R) •
    quantumBasis (cp1QuantumDeformation R) 1
  val_inv := by
    rw [mul_smul_comm, cp1Point_sq, smul_smul, NovikovSeries.single_mul_single, neg_add_cancel,
      mul_one, NovikovSeries.single_zero_one, one_smul]
  inv_val := by
    rw [smul_mul_assoc, cp1Point_sq, smul_smul, NovikovSeries.single_mul_single, neg_add_cancel,
      mul_one, NovikovSeries.single_zero_one, one_smul]
private theorem cp1PointUnit_zpow_even (R : Type u) [CommRing R] (k : ℤ) :
    ((cp1PointUnit R) ^ (2 * k) : (QuantumCohomRing (cp1QuantumDeformation R))ˣ).val =
      NovikovSeries.single (N := Int.castAddHom ℝ) k (1 : R) • 1 := by
  have h2 : ((cp1PointUnit R) ^ (2 : ℤ)).val =
      NovikovSeries.single (N := Int.castAddHom ℝ) 1 (1 : R) • 1 := by
    rw [zpow_two, Units.val_mul]; exact cp1Point_sq R
  have hm2 : ((cp1PointUnit R) ^ (-2 : ℤ)).val =
      NovikovSeries.single (N := Int.castAddHom ℝ) (-1) (1 : R) • 1 := by
    rw [show (-2 : ℤ) = (-1) + (-1) by rfl, zpow_add, Units.val_mul, zpow_neg_one]
    change (NovikovSeries.single (N := Int.castAddHom ℝ) (-1) (1 : R) •
        quantumBasis (cp1QuantumDeformation R) 1) *
      (NovikovSeries.single (N := Int.castAddHom ℝ) (-1) (1 : R) •
        quantumBasis (cp1QuantumDeformation R) 1) = _
    rw [smul_mul_assoc, mul_smul_comm, cp1Point_sq, smul_smul, smul_smul,
      NovikovSeries.single_mul_single, NovikovSeries.single_mul_single, mul_one, mul_one]
    norm_num
  induction k using Int.induction_on with
  | zero => simp [NovikovSeries.single_zero_one]
  | succ m ih =>
    rw [show 2 * ((m : ℤ) + 1) = 2 * m + 2 by ring, zpow_add, Units.val_mul, ih, h2,
      smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, NovikovSeries.single_mul_single, mul_one]
  | pred m ih =>
    rw [show 2 * (-(m : ℤ) - 1) = 2 * (-m) + (-2) by ring, zpow_add, Units.val_mul, ih, hm2,
      smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, NovikovSeries.single_mul_single, mul_one]
    rfl
private theorem cp1_smul_basis_val (R : Type u) [CommRing R] (h10 : (1 : R) ≠ 0)
    (k : ℤ) (i : Fin 2) :
    quantumSpectralVal (cp1QuantumDeformation R)
      (NovikovSeries.single (N := Int.castAddHom ℝ) k (1 : R) •
        quantumBasis (cp1QuantumDeformation R) i) = k := by
  have hne : NovikovSeries.single (N := Int.castAddHom ℝ) k (1 : R) ≠ 0 :=
    fun h0 => h10 (NovikovSeries.single_eq_zero_iff.mp h0)
  have hsupp : spectralSupport (cp1QuantumDeformation R)
      (NovikovSeries.single (N := Int.castAddHom ℝ) k (1 : R) •
        quantumBasis (cp1QuantumDeformation R) i) = {i} := by
    ext j; fin_cases i <;> fin_cases j <;> simp [mem_spectralSupport, hne]
  simp [quantumSpectralVal, hsupp, NovikovSeries.order_single h10]
/-- Explicit Seidel representation of `Multiplicative ℤ` on `cp1QuantumDeformation R`. -/
def cp1SeidelRep (R : Type u) [CommRing R] :
    SeidelRepresentation (Multiplicative ℤ) (cp1QuantumDeformation R) where
  seidelElem g :=
    ((cp1PointUnit R) ^ (Multiplicative.toAdd g)
      : (QuantumCohomRing (cp1QuantumDeformation R))ˣ).val
  maslovShift := MonoidHom.mk ⟨fun g => Multiplicative.ofAdd (2 * Multiplicative.toAdd g), by simp⟩
    fun _ _ => by simp [toAdd_mul, mul_add]
  actionShift := MonoidHom.mk
    ⟨fun g => Multiplicative.ofAdd (((Multiplicative.toAdd g : ℤ) : ℝ) / 2), by simp⟩
    fun _ _ => by simp [toAdd_mul, add_div]
  seidelElem_one := by simp
  seidelElem_mul g₁ g₂ := by rw [toAdd_mul, zpow_add, Units.val_mul]
  seidelElem_even g b hb := by
    fin_cases b <;> (rcases hb with ⟨k, hk⟩; dsimp [cp1GradedFrobenius] at hk; omega)
  seidelElem_deg g := by
    rcases Int.even_or_odd (Multiplicative.toAdd g) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hn : Multiplicative.toAdd g = 2 * k := by omega
      change IsQuantumHomogeneous (cp1QuantumDeformation R) (2 * Multiplicative.toAdd g)
        ((cp1PointUnit R) ^ (Multiplicative.toAdd g)).val
      rw [hn, cp1PointUnit_zpow_even]
      simpa [cp1QuantumDeformation, show 2 * (2 * k) + 0 = 2 * (2 * k) by ring] using
        isQuantumHomogeneous_smul_single (isQuantumHomogeneous_one (cp1QuantumDeformation R)) k 1
    · change IsQuantumHomogeneous (cp1QuantumDeformation R) (2 * Multiplicative.toAdd g)
        ((cp1PointUnit R) ^ (Multiplicative.toAdd g)).val
      rw [hk, zpow_add, zpow_one, Units.val_mul, cp1PointUnit_zpow_even, smul_mul_assoc, one_mul]
      simpa [cp1QuantumDeformation, cp1GradedFrobenius, cp1PointUnit, show 2 * (2 * k) + 2 =
        2 * (2 * k + 1) by ring] using
        isQuantumHomogeneous_smul_single
          (isQuantumHomogeneous_quantumBasis (cp1QuantumDeformation R) 1) k (1 : R)
  seidelElem_val_le_actionShift g hg := by
    have h10 : (1 : R) ≠ 0 := fun h0 => hg (QuantumCohomRing.ext fun _ => NovikovSeries.ext fun _ =>
      by rw [← mul_one ((_ : QuantumCohomRing _).toCoord _ |>.coeff _), h0, mul_zero]; simp)
    change quantumSpectralVal (cp1QuantumDeformation R)
      ((cp1PointUnit R) ^ (Multiplicative.toAdd g)).val ≤ ((Multiplicative.toAdd g : ℤ) : ℝ) / 2
    rcases Int.even_or_odd (Multiplicative.toAdd g) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hn : Multiplicative.toAdd g = 2 * k := by omega
      rw [hn, cp1PointUnit_zpow_even, show (1 : QuantumCohomRing (cp1QuantumDeformation R)) =
        quantumBasis (cp1QuantumDeformation R) 0 by rfl, cp1_smul_basis_val R h10]
      push_cast; linarith
    · rw [hk, zpow_add, zpow_one, Units.val_mul, cp1PointUnit_zpow_even, smul_mul_assoc, one_mul]
      change quantumSpectralVal (cp1QuantumDeformation R)
        (NovikovSeries.single (N := Int.castAddHom ℝ) k (1 : R) •
          quantumBasis (cp1QuantumDeformation R) 1) ≤ ((2 * k + 1 : ℤ) : ℝ) / 2
      rw [cp1_smul_basis_val R h10]; push_cast; linarith
theorem cp1SeidelRep_one_ne_one (R : Type u) [CommRing R] [Nontrivial R] :
    (cp1SeidelRep R).seidelElem (Multiplicative.ofAdd 1) ≠ 1 := by
  intro heq
  have h10 := congrArg (fun x : QuantumCohomRing (cp1QuantumDeformation R) => x.toCoord 1) heq
  have hL : ((cp1SeidelRep R).seidelElem (Multiplicative.ofAdd 1)).toCoord 1 = 1 := by
    simp [cp1SeidelRep, cp1PointUnit]
  have hR : (1 : QuantumCohomRing (cp1QuantumDeformation R)).toCoord 1 = 0 := by
    simp [cp1GradedFrobenius]
  rw [hL, hR, NovikovSeries.one_def] at h10
  exact one_ne_zero (NovikovSeries.single_eq_zero_iff.mp h10)
theorem cp1SeidelRep_val_one (R : Type u) [CommRing R] [Nontrivial R] :
    quantumSpectralVal (cp1QuantumDeformation R)
      ((cp1SeidelRep R).seidelElem (Multiplicative.ofAdd 1)) = 0 := by
  simpa [cp1SeidelRep, cp1PointUnit] using cp1_smul_basis_val R one_ne_zero 0 1
theorem cp1SeidelRep_val_neg_one (R : Type u) [CommRing R] [Nontrivial R] :
    quantumSpectralVal (cp1QuantumDeformation R)
      ((cp1SeidelRep R).seidelElem (Multiplicative.ofAdd (-1))) = -1 := by
  simpa [cp1SeidelRep, cp1PointUnit] using cp1_smul_basis_val R one_ne_zero (-1) 1

end CP1Witness

section TorusWitness
/-- Classical trivial Novikov quantum deformation of any graded Frobenius Poincaré algebra `A`. -/
def classicalQuantumDeformation {R : Type u} {B : Type v} [CommRing R] [Fintype B] [DecidableEq B]
    (A : GradedFrobeniusPoincareAlgebra R B) (H : Type w) [AddCommGroup H] [DecidableEq H]
    (area : H →+ ℝ) :
    NovikovQuantumDeformation A H area 0 where
  gw3 β i j k := if β = 0 then ∑ m, A.cupCoeff i j m * A.metric m k else 0
  gw2 _ _ _ := 0
  divisorPairing _ _ := 0
  novikov_finite C i j k := ({(0 : H)} : Set H).toFinite.subset fun β hβ => by
    by_contra h0; exact hβ.1 (by simp [show β ≠ 0 from h0])
  gw3_zero_area_neg β i j k hβ := by simp [show β ≠ 0 from fun h0 => by subst h0; simp at hβ]
  gw3_zero_class i j k := by simp
  gw3_deg β i j k h := by
    by_cases h0 : β = 0
    · subst h0; simp only [↓reduceIte] at h
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have := A.cupCoeff_deg i j m fun hc => hm (by simp [hc])
      have := A.metric_deg m k fun hm' => hm (by simp [hm']); simp; omega
    · simp [h0] at h
  gw3_symm_left β i j k := by
    by_cases h0 : β = 0
    · subst h0; simp only [↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [A.cupCoeff_comm]; ring
    · simp [h0]
  gw3_symm_right β i j k := by
    by_cases h0 : β = 0
    · subst h0; simp only [↓reduceIte]; rw [A.cupCoeff_frobenius, Finset.mul_sum]
      simp_rw [A.cupCoeff_comm j k, mul_left_comm (A.metric i _), ← Finset.mul_sum,
        A.cupCoeff_frobenius]
    · simp [h0]
  gw3_unitIdx β j k hβ := by simp [hβ]
  gw3_divisor β i j k _ hβ := by simp [hβ]
  gw3_splitting i j k l := by
    let c3 (a b c : B) : R := ∑ m, A.cupCoeff a b m * A.metric m c
    have hconst : ∀ hfin a b c, gwSeriesOf area (fun β i j k => if β = 0 then
        ∑ m, A.cupCoeff i j m * A.metric m k else 0) hfin a b c =
        NovikovSeries.single 0 (c3 a b c) := fun _ a b c => by
      ext β; by_cases h0 : β = 0 <;> simp [gwSeriesOf, h0, c3]
    simp only [hconst, NovikovSeries.single_mul_single, add_zero, sum_single_zero,
      NovikovSeries.smul_single, smul_eq_mul]; congr 1
    have hc3_inv (a b n : B) : ∑ m, c3 a b m * A.metric⁻¹ m n = A.cupCoeff a b n := by
      simp only [c3, Finset.sum_mul]; rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, A.sum_metric_mul_inv]; simp [mul_ite]
    have hcollapse (a b c d : B) : ∑ m, ∑ n, c3 a b m * A.metric⁻¹ m n * c3 n c d =
        ∑ x, (∑ n, A.cupCoeff a b n * A.cupCoeff n c x) * A.metric x d := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hc3_inv, c3, Finset.mul_sum]
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hcollapse i j k l, hcollapse i k j l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcomm : ∑ m, A.cupCoeff i m x * A.cupCoeff j k m =
        koszulSign (R := R) (A.deg j) (A.deg k) * ∑ m, A.cupCoeff i k m * A.cupCoeff m j x := by
      simp_rw [A.cupCoeff_comm j k, mul_left_comm (A.cupCoeff i _ x), ← Finset.mul_sum,
        A.cupCoeff_assoc i k j x]
    rw [A.cupCoeff_assoc i j k x, hcomm]; ring

end TorusWitness

end Geometry.QuantumCohomWDVVSeidel
