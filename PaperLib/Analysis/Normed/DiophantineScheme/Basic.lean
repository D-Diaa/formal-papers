/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Uniform Diophantine Approximation and Abstract Diophantine Schemes

This module provides foundational definitions and basic equivalences for uniform Diophantine
approximation on real matrices and vectors together with the axiomatic framework of Diophantine
schemes:

1. **Coordinate rational affine subspaces and total irrationality**: integer-to-real vector
   embedding `PaperLib.DiophantineApproximation.intVecToReal`, rational affine hyperplanes
   `PaperLib.DiophantineApproximation.rationalHyperplane` and
   `PaperLib.DiophantineApproximation.IsRationalAffineHyperplane`, matrix rational affine subspaces
   `PaperLib.DiophantineApproximation.matrixRationalSubspace` and
   `PaperLib.DiophantineApproximation.IsMatrixRationalHyperplane`, and total irrationality
   `PaperLib.DiophantineApproximation.IsTotallyIrrationalVec` and
   `PaperLib.DiophantineApproximation.IsTotallyIrrational`, including the `ℚ`-linear independence
   characterization.
2. **Uniform approximation, singularity, and uniform exponents**: uniform `f`-approximability
   `PaperLib.DiophantineApproximation.uniformlyApprox` ($\mathrm{UA}_{m,n}(f)$), totally irrational
   uniform `f`-approximability `PaperLib.DiophantineApproximation.uniformlyApproxStar`
   ($\mathrm{UA}^*_{m,n}(f)$), singularity `PaperLib.DiophantineApproximation.IsSingular`, and the
   uniform Diophantine exponent `PaperLib.DiophantineApproximation.uniformExponent`
   ($\hat{\omega}(A)$).
3. **Abstract Diophantine schemes and total density**: abstract Diophantine triples
   `PaperLib.DiophantineApproximation.DiophantineScheme`, admissibility
   `PaperLib.DiophantineApproximation.IsDiophantineScheme`, `(𝒟, f)`-uniform approximation
   `PaperLib.DiophantineApproximation.schemeUniformlyApprox` ($\mathrm{UA}_{\mathcal{X}}(f)$), the
   irrationality measure function `PaperLib.DiophantineApproximation.irrationalityMeasureFun`, the
   standard matrix Diophantine scheme `PaperLib.DiophantineApproximation.stdDiophantineScheme`,
   relative and absolute total density (`PaperLib.DiophantineApproximation.IsTotallyDenseRel`,
   `PaperLib.DiophantineApproximation.IsTotallyDense`), respectfulness
   `PaperLib.DiophantineApproximation.Respects`, and alignment
   `PaperLib.DiophantineApproximation.IsAligned`.
4. **Weighted, higher-order, and degree-`k` uniform approximation**: weighted quasi-norms
   `PaperLib.DiophantineApproximation.weightedNorm`, weighted uniform approximation
   `PaperLib.DiophantineApproximation.weightedUniformlyApprox`,
   `PaperLib.DiophantineApproximation.weightedUniformlyApproxStar`, and
   `PaperLib.DiophantineApproximation.setWeightedUniformlyApprox`, higher-order uniform
   approximation `PaperLib.DiophantineApproximation.uniformlyApproxOrder` and
   `PaperLib.DiophantineApproximation.uniformlyApproxOrderStar`, polynomial height
   `PaperLib.DiophantineApproximation.polyHeight`, degree-`k` uniform approximation
   `PaperLib.DiophantineApproximation.uniformlyApproxDeg`, `k`-singularity
   `PaperLib.DiophantineApproximation.IsKSingular`, and `k`-algebraicity
   `PaperLib.DiophantineApproximation.IsKAlgebraic` /
   `PaperLib.DiophantineApproximation.IsAlgebraic`.

## Main definitions

* `PaperLib.DiophantineApproximation.intVecToReal`,
  `PaperLib.DiophantineApproximation.rationalHyperplane`,
  `PaperLib.DiophantineApproximation.IsRationalAffineHyperplane`,
  `PaperLib.DiophantineApproximation.matrixRationalSubspace`,
  `PaperLib.DiophantineApproximation.IsMatrixRationalHyperplane`,
  `PaperLib.DiophantineApproximation.IsTotallyIrrationalVec`,
  `PaperLib.DiophantineApproximation.IsTotallyIrrational`
* `PaperLib.DiophantineApproximation.uniformlyApprox`,
  `PaperLib.DiophantineApproximation.uniformlyApproxStar`,
  `PaperLib.DiophantineApproximation.IsSingular`,
  `PaperLib.DiophantineApproximation.uniformExponent`
* `PaperLib.DiophantineApproximation.DiophantineScheme`,
  `PaperLib.DiophantineApproximation.IsDiophantineScheme`,
  `PaperLib.DiophantineApproximation.schemeUniformlyApprox`,
  `PaperLib.DiophantineApproximation.irrationalityMeasureFun`,
  `PaperLib.DiophantineApproximation.stdDiophantineScheme`,
  `PaperLib.DiophantineApproximation.IsTotallyDenseRel`,
  `PaperLib.DiophantineApproximation.IsTotallyDense`,
  `PaperLib.DiophantineApproximation.Respects`,
  `PaperLib.DiophantineApproximation.IsAligned`
* `PaperLib.DiophantineApproximation.weightedNorm`,
  `PaperLib.DiophantineApproximation.weightedUniformlyApprox`,
  `PaperLib.DiophantineApproximation.weightedUniformlyApproxStar`,
  `PaperLib.DiophantineApproximation.setWeightedUniformlyApprox`,
  `PaperLib.DiophantineApproximation.uniformlyApproxOrder`,
  `PaperLib.DiophantineApproximation.uniformlyApproxOrderStar`,
  `PaperLib.DiophantineApproximation.monomialCount`,
  `PaperLib.DiophantineApproximation.polyHeight`,
  `PaperLib.DiophantineApproximation.uniformlyApproxDeg`,
  `PaperLib.DiophantineApproximation.IsKSingular`,
  `PaperLib.DiophantineApproximation.IsKAlgebraic`,
  `PaperLib.DiophantineApproximation.IsAlgebraic`

## Main results

* `PaperLib.DiophantineApproximation.isTotallyIrrationalVec_iff_linearIndependent`,
  `PaperLib.DiophantineApproximation.IsTotallyIrrational.mulVec_ne`,
  `PaperLib.DiophantineApproximation.isTotallyIrrational_row_iff`: `ℚ`-linear independence,
  non-annihilation, and row-matrix characterizations of total irrationality.
* `PaperLib.DiophantineApproximation.uniformlyApprox_mono`,
  `PaperLib.DiophantineApproximation.uniformlyApproxStar_mono`,
  `PaperLib.DiophantineApproximation.le_uniformExponent_of_mem`,
  `PaperLib.DiophantineApproximation.uniformExponent_le_iff`,
  `PaperLib.DiophantineApproximation.IsSingular.le_uniformExponent`: monotonicity and uniform
  exponent lower bounds for singular and uniformly approximable matrices.
* `PaperLib.DiophantineApproximation.isDiophantineScheme_std`,
  `PaperLib.DiophantineApproximation.mem_schemeUniformlyApprox_std_iff`,
  `PaperLib.DiophantineApproximation.IsTotallyDense.isTotallyDenseRel`: admissibility and
  universality of the standard matrix Diophantine scheme and total-density implication.
* `PaperLib.DiophantineApproximation.weightedNorm_nonneg`,
  `PaperLib.DiophantineApproximation.weightedNorm_le_iff`,
  `PaperLib.DiophantineApproximation.weightedNorm_one`,
  `PaperLib.DiophantineApproximation.weightedUniformlyApprox_one_one`,
  `PaperLib.DiophantineApproximation.coeff_natAbs_le_polyHeight`,
  `PaperLib.DiophantineApproximation.polyHeight_le_iff`,
  `PaperLib.DiophantineApproximation.polyHeight_eq_zero_iff`,
  `PaperLib.DiophantineApproximation.isAlgebraic_iff_exists_isKAlgebraic`: weighted quasi-norm
  and polynomial-height bounds and unweighted/algebraic equivalences.

## References

* [J. W. S. Cassels, *Some metrical theorems in Diophantine approximation. I*][cassels1950] (1950),
  Proc. Cambridge Philos. Soc. 46, 209–218, doi:10.1017/s0305004100025676, MR36787.
* [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, Chapter 1, ISBN 3-88538-006-4, MR1039321.
* D. Kleinbock and B. Weiss, *Dirichlet's theorem on Diophantine approximation and homogeneous
  flows*, J. Mod. Dyn. 2 (2008), 43–62.
* L. Fishman, D. Simmons, and M. Urbański, *Diophantine approximation in Banach spaces*,
  J. Théor. Nombres Bordeaux 26 (2014), 363–384.
* Y. Bugeaud and M. Laurent, *Exponents of Diophantine approximation and Sturmian continued
  fractions*, Ann. Inst. Fourier 55 (2005), 773–804.

## Tags

Diophantine approximation, uniform approximation, singular matrix, Diophantine scheme,
total density, weighted norm, polynomial height
-/

public section

open Filter Set Topology
open scoped ENNReal Matrix

namespace PaperLib.DiophantineApproximation

/-! ### Coordinate rational affine subspaces and total irrationality -/

section RationalSubspaces

/-- Integer vector cast into `ℝ`. -/
def intVecToReal {k : ℕ} (v : Fin k → ℤ) : Fin k → ℝ := fun i ↦ (v i : ℝ)

/-- Coordinate evaluation of `intVecToReal`. -/
@[simp, grind =]
theorem intVecToReal_apply {k : ℕ} (v : Fin k → ℤ) (i : Fin k) :
    intVecToReal v i = (v i : ℝ) := by rfl

/-- The embedding `intVecToReal` sends `0` to `0`. -/
@[simp]
theorem intVecToReal_zero {k : ℕ} : intVecToReal (0 : Fin k → ℤ) = 0 := by
  ext i
  simp [intVecToReal]

/-- The embedding `intVecToReal` commutes with negation. -/
@[simp]
theorem intVecToReal_neg {k : ℕ} (v : Fin k → ℤ) :
    intVecToReal (-v) = -intVecToReal v := by
  ext i
  simp [intVecToReal]

/-- The embedding `intVecToReal` commutes with addition. -/
@[simp]
theorem intVecToReal_add {k : ℕ} (u v : Fin k → ℤ) :
    intVecToReal (u + v) = intVecToReal u + intVecToReal v := by
  ext i
  simp [intVecToReal]

/-- The embedding `intVecToReal` commutes with subtraction. -/
@[simp]
theorem intVecToReal_sub {k : ℕ} (u v : Fin k → ℤ) :
    intVecToReal (u - v) = intVecToReal u - intVecToReal v := by
  ext i
  simp [intVecToReal]

/-- The embedding `intVecToReal` commutes with `ℤ`-scalar multiplication. -/
theorem intVecToReal_zsmul {k : ℕ} (c : ℤ) (v : Fin k → ℤ) :
    intVecToReal (c • v) = (c : ℝ) • intVecToReal v := by
  ext i
  simp [intVecToReal]

/-- The embedding `intVecToReal` is injective. -/
theorem intVecToReal_injective {k : ℕ} : Function.Injective (intVecToReal (k := k)) := by
  intro u v h
  ext i
  exact Int.cast_injective (congrFun h i)

/-- Equality of real embeddings `intVecToReal` is equivalent to equality of integer vectors. -/
@[simp]
theorem intVecToReal_inj {k : ℕ} {u v : Fin k → ℤ} :
    intVecToReal u = intVecToReal v ↔ u = v :=
  intVecToReal_injective.eq_iff

/-- An integer vector maps to `0` in `ℝ^k` if and only if it is `0`. -/
@[simp]
theorem intVecToReal_eq_zero_iff {k : ℕ} {v : Fin k → ℤ} :
    intVecToReal v = 0 ↔ v = 0 := by
  simpa using intVecToReal_inj (u := v) (v := 0)

/-- Any nonzero integer vector has sup norm at least `1` in `ℝ^k`. -/
theorem one_le_norm_intVecToReal {k : ℕ} {v : Fin k → ℤ} (hv : v ≠ 0) :
    (1 : ℝ) ≤ ‖intVecToReal v‖ := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  have h1 : (1 : ℝ) ≤ |(v j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hj₀
  have hle : ‖intVecToReal v j₀‖ ≤ ‖intVecToReal v‖ := norm_le_pi_norm _ j₀
  rw [intVecToReal_apply, Real.norm_eq_abs] at hle
  exact h1.trans hle

/-- The sup norm `‖intVecToReal v‖` is strictly positive if and only if `v ≠ 0`. -/
theorem norm_intVecToReal_pos_iff {k : ℕ} {v : Fin k → ℤ} :
    0 < ‖intVecToReal v‖ ↔ v ≠ 0 := by
  constructor
  · intro hpos h0
    subst h0
    simp at hpos
  · intro hv
    exact zero_lt_one.trans_le (one_le_norm_intVecToReal hv)

/-- The rational affine hyperplane `{x : Fin k → ℝ | ∑ i, (q i : ℝ) * x i = (p : ℝ)}`
associated to `(p, q) ∈ ℤ × (ℤ^k \ {0})`. -/
def rationalHyperplane {k : ℕ} (p : ℤ) (q : Fin k → ℤ) : Set (Fin k → ℝ) :=
  {x | ∑ i, (q i : ℝ) * x i = (p : ℝ)}

/-- Membership characterization for `rationalHyperplane`. -/
@[simp, grind =]
theorem mem_rationalHyperplane {k : ℕ} {p : ℤ} {q : Fin k → ℤ} {x : Fin k → ℝ} :
    x ∈ rationalHyperplane p q ↔ ∑ i, (q i : ℝ) * x i = (p : ℝ) := Iff.rfl

/-- Every coordinate rational affine hyperplane is closed in `Fin k → ℝ`. -/
theorem isClosed_rationalHyperplane {k : ℕ} (p : ℤ) (q : Fin k → ℤ) :
    IsClosed (rationalHyperplane p q) := by
  refine isClosed_eq ?_ continuous_const
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

/-- A subset `H` of `Fin k → ℝ` is a *rational affine hyperplane* if `H = rationalHyperplane p q`
for some `p : ℤ` and nonzero `q : Fin k → ℤ`. -/
def IsRationalAffineHyperplane {k : ℕ} (H : Set (Fin k → ℝ)) : Prop :=
  ∃ (p : ℤ) (q : Fin k → ℤ), q ≠ 0 ∧ H = rationalHyperplane p q

/-- Characterization of `IsRationalAffineHyperplane`. -/
theorem isRationalAffineHyperplane_iff {k : ℕ} {H : Set (Fin k → ℝ)} :
    IsRationalAffineHyperplane H ↔
      ∃ (p : ℤ) (q : Fin k → ℤ), q ≠ 0 ∧ H = rationalHyperplane p q := Iff.rfl

/-- Every `rationalHyperplane p q` with `q ≠ 0` is a rational affine hyperplane. -/
theorem IsRationalAffineHyperplane.rationalHyperplane {k : ℕ} (p : ℤ) {q : Fin k → ℤ}
    (hq : q ≠ 0) : IsRationalAffineHyperplane (rationalHyperplane p q) :=
  ⟨p, q, hq, rfl⟩

/-- Every rational affine hyperplane in `Fin k → ℝ` is closed. -/
theorem IsRationalAffineHyperplane.isClosed {k : ℕ} {H : Set (Fin k → ℝ)}
    (hH : IsRationalAffineHyperplane H) : IsClosed H := by
  rcases hH with ⟨p, _, _, rfl⟩
  exact isClosed_rationalHyperplane p _

/-- The matrix rational affine subspace `{A : Matrix (Fin m) (Fin n) ℝ | A *ᵥ q = p}`. -/
def matrixRationalSubspace {m n : ℕ} (p : Fin m → ℤ) (q : Fin n → ℤ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | A *ᵥ intVecToReal q = intVecToReal p}

/-- Membership characterization for `matrixRationalSubspace`. -/
@[simp, grind =]
theorem mem_matrixRationalSubspace {m n : ℕ} {p : Fin m → ℤ} {q : Fin n → ℤ}
    {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ matrixRationalSubspace p q ↔ A *ᵥ intVecToReal q = intVecToReal p := Iff.rfl

/-- Every matrix rational affine subspace is closed in `Matrix (Fin m) (Fin n) ℝ`. -/
theorem isClosed_matrixRationalSubspace {m n : ℕ} (p : Fin m → ℤ) (q : Fin n → ℤ) :
    IsClosed (matrixRationalSubspace p q) :=
  isClosed_eq (continuous_id.matrix_mulVec continuous_const) continuous_const

/-- A subset `H` of `Matrix (Fin m) (Fin n) ℝ` is a *rational affine hyperplane* if it is cut out
by a single nontrivial integer affine equation `∑ i j, (c i j : ℝ) * A i j = (d : ℝ)`. -/
def IsMatrixRationalHyperplane {m n : ℕ} (H : Set (Matrix (Fin m) (Fin n) ℝ)) : Prop :=
  ∃ (d : ℤ) (c : Matrix (Fin m) (Fin n) ℤ), c ≠ 0 ∧
    H = {A | ∑ i, ∑ j, (c i j : ℝ) * A i j = (d : ℝ)}

/-- Characterization of `IsMatrixRationalHyperplane`. -/
theorem isMatrixRationalHyperplane_iff {m n : ℕ} {H : Set (Matrix (Fin m) (Fin n) ℝ)} :
    IsMatrixRationalHyperplane H ↔
      ∃ (d : ℤ) (c : Matrix (Fin m) (Fin n) ℤ), c ≠ 0 ∧
        H = {A | ∑ i, ∑ j, (c i j : ℝ) * A i j = (d : ℝ)} := Iff.rfl

/-- Every matrix rational affine hyperplane is closed in `Matrix (Fin m) (Fin n) ℝ`. -/
theorem IsMatrixRationalHyperplane.isClosed {m n : ℕ} {H : Set (Matrix (Fin m) (Fin n) ℝ)}
    (hH : IsMatrixRationalHyperplane H) : IsClosed H := by
  rcases hH with ⟨d, c, _, rfl⟩
  refine isClosed_eq ?_ continuous_const
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

/-- A vector `x : Fin k → ℝ` is *totally irrational* if it does not lie on any rational affine
hyperplane of `ℝ^k`. -/
def IsTotallyIrrationalVec {k : ℕ} (x : Fin k → ℝ) : Prop :=
  ∀ (p : ℤ) (q : Fin k → ℤ), q ≠ 0 → x ∉ rationalHyperplane p q

/-- Characterization of `IsTotallyIrrationalVec`. -/
theorem isTotallyIrrationalVec_iff {k : ℕ} {x : Fin k → ℝ} :
    IsTotallyIrrationalVec x ↔ ∀ (p : ℤ) (q : Fin k → ℤ), q ≠ 0 →
      ∑ i, (q i : ℝ) * x i ≠ (p : ℝ) := Iff.rfl

/-- A totally irrational vector lies outside every coordinate rational affine hyperplane. -/
theorem IsTotallyIrrationalVec.notMem_rationalHyperplane {k : ℕ} {x : Fin k → ℝ}
    (hx : IsTotallyIrrationalVec x) (p : ℤ) {q : Fin k → ℤ} (hq : q ≠ 0) :
    x ∉ rationalHyperplane p q :=
  hx p q hq

/-- A totally irrational vector satisfies no nontrivial integer affine relation. -/
theorem IsTotallyIrrationalVec.sum_mul_ne {k : ℕ} {x : Fin k → ℝ}
    (hx : IsTotallyIrrationalVec x) (p : ℤ) {q : Fin k → ℤ} (hq : q ≠ 0) :
    ∑ i, (q i : ℝ) * x i ≠ (p : ℝ) :=
  hx p q hq

/-- Every vector in `Fin 0 → ℝ` is vacuously totally irrational. -/
@[simp]
theorem isTotallyIrrationalVec_zero_dim (x : Fin 0 → ℝ) : IsTotallyIrrationalVec x :=
  fun _ _ hq ↦ absurd (Subsingleton.elim _ _) hq

private lemma clearDenom_rat_linearRelation {k : ℕ} {x : Fin k → ℝ} (c : Option (Fin k) → ℚ)
    (hc : (c none : ℝ) + ∑ i : Fin k, (c (some i) : ℝ) * x i = 0) :
    ∃ (D : ℕ) (z : Option (Fin k) → ℤ), 0 < D ∧
      (∀ r, (D : ℚ) * c r = z r) ∧
      (z none : ℝ) + ∑ i : Fin k, (z (some i) : ℝ) * x i = 0 := by
  set D : ℕ := ∏ r : Option (Fin k), (c r).den
  have hD_pos : 0 < D := Finset.prod_pos fun r _ ↦ (c r).pos
  let z : Option (Fin k) → ℤ := fun r ↦
    (c r).num * ∏ s ∈ Finset.univ.erase r, ((c s).den : ℤ)
  have hz (r : Option (Fin k)) : (D : ℚ) * c r = z r := by
    have hmul : D = (c r).den * ∏ s ∈ Finset.univ.erase r, (c s).den :=
      (Finset.mul_prod_erase Finset.univ (fun s ↦ (c s).den) (Finset.mem_univ r)).symm
    have hcast : ((D : ℚ) * c r) =
        (c r * ((c r).den : ℚ)) * ∏ s ∈ Finset.univ.erase r, ((c s).den : ℚ) := by
      rw [hmul, Nat.cast_mul, Nat.cast_prod]
      ring
    rw [hcast, Rat.mul_den_eq_num]
    push_cast [z]
    ring
  have hsumZ : (z none : ℝ) + ∑ i : Fin k, (z (some i) : ℝ) * x i = 0 := by
    have hscaled : ((D : ℚ) : ℝ) * ((c none : ℝ) + ∑ i : Fin k, (c (some i) : ℝ) * x i) = 0 := by
      rw [hc, mul_zero]
    rw [mul_add, Finset.mul_sum] at hscaled
    have hnone : ((D : ℚ) : ℝ) * (c none : ℝ) = (z none : ℝ) := by
      exact_mod_cast hz none
    have hsome (i : Fin k) :
        ((D : ℚ) : ℝ) * ((c (some i) : ℝ) * x i) = (z (some i) : ℝ) * x i := by
      have hi : ((D : ℚ) : ℝ) * (c (some i) : ℝ) = (z (some i) : ℝ) := by
        exact_mod_cast hz (some i)
      rw [← mul_assoc, hi]
    rw [hnone] at hscaled
    simp_rw [hsome] at hscaled
    exact hscaled
  exact ⟨D, z, hD_pos, hz, hsumZ⟩

/-- Total irrationality of `x : Fin k → ℝ` is equivalent to `ℚ`-linear independence of `1` and the
coordinates `x i`. -/
theorem isTotallyIrrationalVec_iff_linearIndependent {k : ℕ} {x : Fin k → ℝ} :
    IsTotallyIrrationalVec x ↔
      LinearIndependent ℚ (fun r : Option (Fin k) ↦ Option.elim r (1 : ℝ) x) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hx c hc
    have hc' : (c none : ℝ) + ∑ i : Fin k, (c (some i) : ℝ) * x i = 0 := by
      simpa [Fintype.sum_option, Rat.smul_def] using hc
    obtain ⟨D, z, hD_pos, hz, hsumZ⟩ := clearDenom_rat_linearRelation c hc'
    have hz_some : (fun i : Fin k ↦ z (some i)) = 0 := by
      by_contra hne
      have hrel : ∑ i : Fin k, (z (some i) : ℝ) * x i = ((-z none : ℤ) : ℝ) := by
        push_cast
        linarith
      exact hx (-z none) (fun i ↦ z (some i)) hne hrel
    have hc_some : ∀ i : Fin k, c (some i) = 0 := by
      intro i
      have hzi : (D : ℚ) * c (some i) = 0 := by
        have hzi' := congrFun hz_some i
        simpa [hzi'] using hz (some i)
      exact (mul_eq_zero.mp hzi).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
    have hc_none : c none = 0 := by
      have h0 : (c none : ℝ) = 0 := by simpa [hc_some] using hc'
      exact Rat.cast_eq_zero.mp h0
    intro r
    cases r with
    | none => exact hc_none
    | some i => exact hc_some i
  · intro h p q hq hrel
    rw [mem_rationalHyperplane] at hrel
    let c : Option (Fin k) → ℚ := fun r ↦ Option.elim r (-p : ℚ) (fun i ↦ (q i : ℚ))
    have hc : ∑ r : Option (Fin k), c r • Option.elim r (1 : ℝ) x = 0 := by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, c,
        Rat.smul_def, Rat.cast_neg, Rat.cast_intCast, mul_one]
      linarith
    have hc0 := h c hc
    apply hq
    ext i
    simpa [c] using hc0 (some i)

/-- A matrix `A : Matrix (Fin m) (Fin n) ℝ` is *totally irrational* if it does not lie in any
rational affine hyperplane of `M_{m,n}(ℝ)`. -/
def IsTotallyIrrational {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (d : ℤ) (c : Matrix (Fin m) (Fin n) ℤ), c ≠ 0 →
    ∑ i, ∑ j, (c i j : ℝ) * A i j ≠ (d : ℝ)

/-- Characterization of `IsTotallyIrrational`. -/
theorem isTotallyIrrational_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsTotallyIrrational A ↔
      ∀ (d : ℤ) (c : Matrix (Fin m) (Fin n) ℤ), c ≠ 0 →
        ∑ i, ∑ j, (c i j : ℝ) * A i j ≠ (d : ℝ) := Iff.rfl

/-- A totally irrational matrix satisfies no nontrivial integer affine relation. -/
theorem IsTotallyIrrational.sum_mul_ne {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsTotallyIrrational A) (d : ℤ) {c : Matrix (Fin m) (Fin n) ℤ} (hc : c ≠ 0) :
    ∑ i, ∑ j, (c i j : ℝ) * A i j ≠ (d : ℝ) :=
  hA d c hc

/-- Every totally irrational `m × n` matrix satisfies `A *ᵥ q ≠ p` for all `(p, q) ∈ ℤ^m ×
(ℤ^n \ {0})` when `0 < m`. -/
theorem IsTotallyIrrational.mulVec_ne {m n : ℕ} (hm : 0 < m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsTotallyIrrational A) {p : Fin m → ℤ} {q : Fin n → ℤ} (hq : q ≠ 0) :
    A *ᵥ intVecToReal q ≠ intVecToReal p := by
  intro heq
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hq
  obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hm
  let c : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j ↦ if i = i₀ then q j else 0
  have hc : c ≠ 0 := by
    intro h0
    have h0' := congrFun (congrFun h0 i₀) j₀
    simp only [c, Matrix.of_apply, ↓reduceIte, Matrix.zero_apply] at h0'
    exact hj₀ h0'
  have hsum : ∑ i, ∑ j, (c i j : ℝ) * A i j = (p i₀ : ℝ) := by
    have hi := congrFun heq i₀
    simp only [Matrix.mulVec, dotProduct, intVecToReal_apply] at hi
    rw [Finset.sum_eq_single i₀]
    · simp only [c, Matrix.of_apply, ↓reduceIte]
      calc ∑ j, (q j : ℝ) * A i₀ j
          = ∑ j, A i₀ j * (q j : ℝ) := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ = (p i₀ : ℝ) := hi
    · intro i _ hii
      simp [c, hii]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  exact hA (p i₀) c hc hsum

/-- Every totally irrational `m × n` matrix with `0 < m` avoids all matrix rational affine
subspaces `matrixRationalSubspace p q` with `q ≠ 0`. -/
theorem IsTotallyIrrational.notMem_matrixRationalSubspace {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsTotallyIrrational A) (p : Fin m → ℤ)
    {q : Fin n → ℤ} (hq : q ≠ 0) : A ∉ matrixRationalSubspace p q :=
  hA.mulVec_ne hm hq

/-- A row vector `x : Fin n → ℝ` (viewed as a `1 × n` matrix) is totally irrational as a matrix if
and only if `IsTotallyIrrationalVec x`. -/
theorem isTotallyIrrational_row_iff {n : ℕ} {x : Fin n → ℝ} :
    IsTotallyIrrational (Matrix.of fun (_ : Fin 1) j ↦ x j) ↔ IsTotallyIrrationalVec x := by
  constructor
  · intro h p q hq hrel
    let c : Matrix (Fin 1) (Fin n) ℤ := Matrix.of fun _ j ↦ q j
    have hc : c ≠ 0 := fun h0 ↦ hq (funext fun j ↦ congrFun (congrFun h0 0) j)
    refine h p c hc ?_
    simpa [c] using hrel
  · intro h d c hc hsum
    have hq : (fun j ↦ c 0 j) ≠ 0 := fun h0 ↦ hc (Matrix.ext fun i j ↦ by
      rw [Fin.fin_one_eq_zero i]
      exact congrFun h0 j)
    refine h d (fun j ↦ c 0 j) hq ?_
    simpa using hsum

end RationalSubspaces

/-! ### Uniform approximation, singularity, and uniform exponent -/

section UniformApprox

/-- A matrix `A : Matrix (Fin m) (Fin n) ℝ` is *uniformly `f`-approximable* (`A ∈ UA_{m,n}(f)`)
if for all sufficiently large `t > 0` there exist `q ∈ ℤ^n \ {0}` and `p ∈ ℤ^m` with
`‖q‖ ≤ t` and `‖A q - p‖ ≤ f t` (with sup norms). -/
def uniformlyApprox (m n : ℕ) (f : ℝ → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t →
    ∃ (p : Fin m → ℤ) (q : Fin n → ℤ), q ≠ 0 ∧
      ‖intVecToReal q‖ ≤ t ∧ ‖A *ᵥ intVecToReal q - intVecToReal p‖ ≤ f t}

/-- Membership characterization for `uniformlyApprox`. -/
theorem mem_uniformlyApprox {m n : ℕ} {f : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ uniformlyApprox m n f ↔
      ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t →
        ∃ (p : Fin m → ℤ) (q : Fin n → ℤ), q ≠ 0 ∧
          ‖intVecToReal q‖ ≤ t ∧ ‖A *ᵥ intVecToReal q - intVecToReal p‖ ≤ f t := Iff.rfl

/-- `Filter.Eventually` characterization of `uniformlyApprox` along `Filter.atTop`. -/
theorem mem_uniformlyApprox_iff_eventually {m n : ℕ} {f : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ uniformlyApprox m n f ↔
      ∀ᶠ t : ℝ in atTop,
        ∃ (p : Fin m → ℤ) (q : Fin n → ℤ), q ≠ 0 ∧
          ‖intVecToReal q‖ ≤ t ∧ ‖A *ᵥ intVecToReal q - intVecToReal p‖ ≤ f t := by
  rw [mem_uniformlyApprox, eventually_atTop]
  constructor
  · rintro ⟨t₀, ht₀⟩
    refine ⟨max t₀ 1, fun t ht ↦ ht₀ t ?_ ?_⟩
    · exact le_trans (le_max_left _ _) ht
    · exact lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
  · rintro ⟨t₀, ht₀⟩
    exact ⟨t₀, fun t ht _ ↦ ht₀ t ht⟩

/-- The set `UA*_{m,n}(f)` of totally irrational uniformly `f`-approximable `m × n` matrices. -/
def uniformlyApproxStar (m n : ℕ) (f : ℝ → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A ∈ uniformlyApprox m n f | IsTotallyIrrational A}

/-- Membership characterization for `uniformlyApproxStar`. -/
theorem mem_uniformlyApproxStar {m n : ℕ} {f : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ uniformlyApproxStar m n f ↔ A ∈ uniformlyApprox m n f ∧ IsTotallyIrrational A := Iff.rfl

/-- Every matrix in `uniformlyApproxStar m n f` lies in `uniformlyApprox m n f`. -/
theorem uniformlyApproxStar_subset (m n : ℕ) (f : ℝ → ℝ) :
    uniformlyApproxStar m n f ⊆ uniformlyApprox m n f :=
  fun _ hA ↦ hA.1

/-- Monotonicity of `uniformlyApprox m n` in the approximating function on `(0, ∞)`. -/
@[gcongr]
theorem uniformlyApprox_mono {m n : ℕ} {f g : ℝ → ℝ}
    (hfg : ∀ t > 0, f t ≤ g t) : uniformlyApprox m n f ⊆ uniformlyApprox m n g := by
  rintro A ⟨t₀, ht₀⟩
  refine ⟨t₀, fun t ht htp ↦ ?_⟩
  obtain ⟨p, q, hq, hqn, hAp⟩ := ht₀ t ht htp
  exact ⟨p, q, hq, hqn, hAp.trans (hfg t htp)⟩

/-- Monotonicity of `uniformlyApproxStar m n` in the approximating function on `(0, ∞)`. -/
@[gcongr]
theorem uniformlyApproxStar_mono {m n : ℕ} {f g : ℝ → ℝ}
    (hfg : ∀ t > 0, f t ≤ g t) : uniformlyApproxStar m n f ⊆ uniformlyApproxStar m n g :=
  fun _ ⟨hA, hirr⟩ ↦ ⟨uniformlyApprox_mono hfg hA, hirr⟩

/-- An `m × n` real matrix `A` is *singular* (`A ∈ Sing_{m,n}`) if for every `ε > 0`,
`A ∈ UA_{m,n}(t ↦ ε * t ^ (-(n : ℝ) / m))`. -/
def IsSingular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ ε > 0, A ∈ uniformlyApprox m n (fun t ↦ ε * t ^ (-(n : ℝ) / m))

/-- Characterization of `IsSingular`. -/
theorem isSingular_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsSingular A ↔ ∀ ε > 0, A ∈ uniformlyApprox m n (fun t ↦ ε * t ^ (-(n : ℝ) / m)) := Iff.rfl

/-- Membership in `uniformlyApprox` extracted from singularity at tolerance `ε > 0`. -/
theorem IsSingular.mem_uniformlyApprox {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsSingular A) {ε : ℝ} (hε : 0 < ε) :
    A ∈ uniformlyApprox m n (fun t ↦ ε * t ^ (-(n : ℝ) / m)) :=
  hA ε hε

/-- The *uniform Diophantine exponent* `ω̂(A)` in `ℝ≥0∞`: the supremum of `a > 0` such that
`A ∈ UA_{m,n}(t ↦ t ^ (-a))`. -/
noncomputable def uniformExponent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (_ : 0 < a ∧ A ∈ uniformlyApprox m n (fun t ↦ t ^ (-a))), ENNReal.ofReal a

/-- Unfolding formula for `uniformExponent`. -/
theorem uniformExponent_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    uniformExponent A =
      ⨆ (a : ℝ) (_ : 0 < a ∧ A ∈ uniformlyApprox m n (fun t ↦ t ^ (-a))),
        ENNReal.ofReal a := by rfl

/-- Any exponent `a > 0` witnessing `A ∈ UA_{m,n}(t ↦ t ^ (-a))` bounds `uniformExponent A` from
below. -/
theorem le_uniformExponent_of_mem {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {a : ℝ}
    (ha : 0 < a) (hA : A ∈ uniformlyApprox m n (fun t ↦ t ^ (-a))) :
    ENNReal.ofReal a ≤ uniformExponent A :=
  le_iSup_of_le a <| le_iSup_of_le ⟨ha, hA⟩ le_rfl

/-- Characterization of upper bounds on `uniformExponent A`. -/
theorem uniformExponent_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {c : ℝ≥0∞} :
    uniformExponent A ≤ c ↔
      ∀ a : ℝ, 0 < a → A ∈ uniformlyApprox m n (fun t ↦ t ^ (-a)) → ENNReal.ofReal a ≤ c := by
  simp only [uniformExponent, iSup_le_iff, and_imp]

/-- Every singular `m × n` matrix with `0 < m` and `0 < n` has uniform Diophantine exponent at
least `n / m`. -/
theorem IsSingular.le_uniformExponent {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSingular A) :
    ENNReal.ofReal ((n : ℝ) / m) ≤ uniformExponent A := by
  refine le_uniformExponent_of_mem (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)) ?_
  simpa [neg_div] using hA 1 zero_lt_one

end UniformApprox

/-! ### Abstract Diophantine schemes, total density, respectfulness, and alignment -/

section Schemes

/-- An abstract Diophantine triple `(X, 𝒟, ℋ)` consisting of generalized distance functions
`distFun : ι → X → ℝ` and heights `height : ι → ℝ`. -/
@[ext]
structure DiophantineScheme (X : Type*) (ι : Type*) where
  /-- Generalized distance functions `d_s : X → ℝ`. -/
  distFun : ι → X → ℝ
  /-- Height values `h_s : ℝ`. -/
  height : ι → ℝ

/-- A `DiophantineScheme X ι` is admissible when `X` is a topological space, each `distFun s` is
continuous and nonnegative, and each `height s` is strictly positive. -/
def IsDiophantineScheme {X ι : Type*} [TopologicalSpace X] (𝒟 : DiophantineScheme X ι) : Prop :=
  (∀ s, Continuous (𝒟.distFun s)) ∧ (∀ s x, 0 ≤ 𝒟.distFun s x) ∧ (∀ s, 0 < 𝒟.height s)

/-- Characterization of `IsDiophantineScheme`. -/
theorem isDiophantineScheme_iff {X ι : Type*} [TopologicalSpace X]
    {𝒟 : DiophantineScheme X ι} :
    IsDiophantineScheme 𝒟 ↔
      (∀ s, Continuous (𝒟.distFun s)) ∧ (∀ s x, 0 ≤ 𝒟.distFun s x) ∧ (∀ s, 0 < 𝒟.height s) :=
  Iff.rfl

/-- Every distance function of an admissible Diophantine scheme is continuous. -/
@[fun_prop]
theorem IsDiophantineScheme.continuous_distFun {X ι : Type*} [TopologicalSpace X]
    {𝒟 : DiophantineScheme X ι} (h𝒟 : IsDiophantineScheme 𝒟) (s : ι) :
    Continuous (𝒟.distFun s) :=
  h𝒟.1 s

/-- Every distance function of an admissible Diophantine scheme is nonnegative. -/
theorem IsDiophantineScheme.distFun_nonneg {X ι : Type*} [TopologicalSpace X]
    {𝒟 : DiophantineScheme X ι} (h𝒟 : IsDiophantineScheme 𝒟) (s : ι) (x : X) :
    0 ≤ 𝒟.distFun s x :=
  h𝒟.2.1 s x

/-- Every height of an admissible Diophantine scheme is strictly positive. -/
theorem IsDiophantineScheme.height_pos {X ι : Type*} [TopologicalSpace X]
    {𝒟 : DiophantineScheme X ι} (h𝒟 : IsDiophantineScheme 𝒟) (s : ι) :
    0 < 𝒟.height s :=
  h𝒟.2.2 s

/-- The set `UA_{\mathcal{X}}(f)` of `(𝒟, f)`-uniform points in `X`: points `x` such that for
all sufficiently large `t > 0`, there is `s : ι` with `𝒟.distFun s x ≤ f t` and `𝒟.height s ≤ t`. -/
def schemeUniformlyApprox {X ι : Type*} (𝒟 : DiophantineScheme X ι) (f : ℝ → ℝ) : Set X :=
  {x | ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t → ∃ s : ι, 𝒟.distFun s x ≤ f t ∧ 𝒟.height s ≤ t}

/-- Membership characterization for `schemeUniformlyApprox`. -/
theorem mem_schemeUniformlyApprox {X ι : Type*} {𝒟 : DiophantineScheme X ι} {f : ℝ → ℝ}
    {x : X} :
    x ∈ schemeUniformlyApprox 𝒟 f ↔
      ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t → ∃ s : ι, 𝒟.distFun s x ≤ f t ∧ 𝒟.height s ≤ t := Iff.rfl

/-- Monotonicity of `schemeUniformlyApprox 𝒟` in the approximating function on `(0, ∞)`. -/
@[gcongr]
theorem schemeUniformlyApprox_mono {X ι : Type*} (𝒟 : DiophantineScheme X ι) {f g : ℝ → ℝ}
    (hfg : ∀ t > 0, f t ≤ g t) :
    schemeUniformlyApprox 𝒟 f ⊆ schemeUniformlyApprox 𝒟 g := by
  rintro x ⟨t₀, ht₀⟩
  refine ⟨t₀, fun t ht htp ↦ ?_⟩
  obtain ⟨s, hd, hh⟩ := ht₀ t ht htp
  exact ⟨s, hd.trans (hfg t htp), hh⟩

/-- The irrationality measure function `ψ_x(t) = inf { d_s(x) | h_s ≤ t }` associated with a
Diophantine scheme `𝒟`. -/
noncomputable def irrationalityMeasureFun {X ι : Type*} (𝒟 : DiophantineScheme X ι) (x : X)
    (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ s : ι, 𝒟.height s ≤ t ∧ r = 𝒟.distFun s x}

/-- Unfolding formula for `irrationalityMeasureFun`. -/
theorem irrationalityMeasureFun_def {X ι : Type*} (𝒟 : DiophantineScheme X ι) (x : X) (t : ℝ) :
    irrationalityMeasureFun 𝒟 x t =
      sInf {r : ℝ | ∃ s : ι, 𝒟.height s ≤ t ∧ r = 𝒟.distFun s x} := by rfl

/-- The irrationality measure function of an admissible Diophantine scheme is nonnegative. -/
theorem irrationalityMeasureFun_nonneg {X ι : Type*} [TopologicalSpace X]
    {𝒟 : DiophantineScheme X ι} (h𝒟 : IsDiophantineScheme 𝒟) (x : X) (t : ℝ) :
    0 ≤ irrationalityMeasureFun 𝒟 x t :=
  Real.sInf_nonneg fun _ ⟨s, _, hr⟩ ↦ hr ▸ h𝒟.distFun_nonneg s x

/-- Upper bound on `irrationalityMeasureFun 𝒟 x t` from any index `s` of height at most `t`. -/
theorem irrationalityMeasureFun_le {X ι : Type*} [TopologicalSpace X]
    {𝒟 : DiophantineScheme X ι} (h𝒟 : IsDiophantineScheme 𝒟) {x : X} {t : ℝ} {s : ι}
    (hs : 𝒟.height s ≤ t) :
    irrationalityMeasureFun 𝒟 x t ≤ 𝒟.distFun s x :=
  csInf_le ⟨0, fun _ ⟨s', _, hr⟩ ↦ hr ▸ h𝒟.distFun_nonneg s' x⟩ ⟨s, hs, rfl⟩

/-- Monotonicity of `irrationalityMeasureFun 𝒟 x` in `t`, guarded by nonemptiness of the
height-bounded index set at `t₁`. -/
theorem irrationalityMeasureFun_le_of_le {X ι : Type*} [TopologicalSpace X]
    {𝒟 : DiophantineScheme X ι} (h𝒟 : IsDiophantineScheme 𝒟) (x : X) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (hne : ∃ s : ι, 𝒟.height s ≤ t₁) :
    irrationalityMeasureFun 𝒟 x t₂ ≤ irrationalityMeasureFun 𝒟 x t₁ := by
  obtain ⟨s₀, hs₀⟩ := hne
  refine csInf_le_csInf ⟨0, fun _ ⟨s', _, hr⟩ ↦ hr ▸ h𝒟.distFun_nonneg s' x⟩
    ⟨𝒟.distFun s₀ x, s₀, hs₀, rfl⟩ ?_
  rintro r ⟨s, hs, rfl⟩
  exact ⟨s, hs.trans ht, rfl⟩

/-- The standard Diophantine scheme `\mathcal{X}_{m,n}` on `Matrix (Fin m) (Fin n) ℝ`, indexed
by `(p, q) ∈ ℤ^m × (ℤ^n \ {0})`. -/
@[expose]
def stdDiophantineScheme (m n : ℕ) :
    DiophantineScheme (Matrix (Fin m) (Fin n) ℝ) ((Fin m → ℤ) × {q : Fin n → ℤ // q ≠ 0}) where
  distFun s A := ‖A *ᵥ intVecToReal s.2.1 - intVecToReal s.1‖
  height s := ‖intVecToReal s.2.1‖

/-- Distance function evaluation for `stdDiophantineScheme`. -/
@[simp, grind =]
theorem stdDiophantineScheme_distFun {m n : ℕ}
    (s : (Fin m → ℤ) × {q : Fin n → ℤ // q ≠ 0}) (A : Matrix (Fin m) (Fin n) ℝ) :
    (stdDiophantineScheme m n).distFun s A =
      ‖A *ᵥ intVecToReal s.2.1 - intVecToReal s.1‖ := by rfl

/-- Height evaluation for `stdDiophantineScheme`. -/
@[simp, grind =]
theorem stdDiophantineScheme_height {m n : ℕ}
    (s : (Fin m → ℤ) × {q : Fin n → ℤ // q ≠ 0}) :
    (stdDiophantineScheme m n).height s = ‖intVecToReal s.2.1‖ := by rfl

/-- The standard scheme `stdDiophantineScheme m n` satisfies `IsDiophantineScheme`. -/
theorem isDiophantineScheme_std (m n : ℕ) :
    IsDiophantineScheme (stdDiophantineScheme m n) := by
  refine ⟨fun s ↦ ?_, fun _ _ ↦ norm_nonneg _, fun s ↦ ?_⟩
  · exact ((continuous_id.matrix_mulVec continuous_const).sub continuous_const).norm
  · exact norm_intVecToReal_pos_iff.mpr s.2.2

/-- A matrix is `f`-uniform if and only if it is `(stdDiophantineScheme m n, f)`-uniform. -/
theorem mem_schemeUniformlyApprox_std_iff {m n : ℕ} {f : ℝ → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ schemeUniformlyApprox (stdDiophantineScheme m n) f ↔ A ∈ uniformlyApprox m n f := by
  simp only [mem_schemeUniformlyApprox, mem_uniformlyApprox, stdDiophantineScheme_distFun,
    stdDiophantineScheme_height]
  constructor
  · rintro ⟨t₀, ht₀⟩
    refine ⟨t₀, fun t ht htp ↦ ?_⟩
    obtain ⟨⟨p, ⟨q, hq⟩⟩, h1, h2⟩ := ht₀ t ht htp
    exact ⟨p, q, hq, h2, h1⟩
  · rintro ⟨t₀, ht₀⟩
    refine ⟨t₀, fun t ht htp ↦ ?_⟩
    obtain ⟨p, q, hq, hqn, hAp⟩ := ht₀ t ht htp
    exact ⟨⟨p, ⟨q, hq⟩⟩, hAp, hqn⟩

/-- A family `L : ιL → Set Y` is *totally dense relative to* `R : ιR → Set Y` if `⋃ i, L i` is
dense in `Y`, and for every open `W ⊆ Y`, every `i` with `(L i ∩ W).Nonempty`, and every `r`,
there exists `j` with `(L j ∩ L i ∩ W).Nonempty` and `¬ L j ⊆ R r`. -/
def IsTotallyDenseRel {Y : Type*} [TopologicalSpace Y] {ιL ιR : Type*}
    (L : ιL → Set Y) (R : ιR → Set Y) : Prop :=
  Dense (⋃ i, L i) ∧
    ∀ (W : Set Y), IsOpen W → ∀ i, (L i ∩ W).Nonempty → ∀ r,
      ∃ j, (L j ∩ L i ∩ W).Nonempty ∧ ¬ L j ⊆ R r

/-- Characterization of `IsTotallyDenseRel`. -/
theorem isTotallyDenseRel_iff {Y : Type*} [TopologicalSpace Y] {ιL ιR : Type*}
    {L : ιL → Set Y} {R : ιR → Set Y} :
    IsTotallyDenseRel L R ↔
      Dense (⋃ i, L i) ∧
        ∀ (W : Set Y), IsOpen W → ∀ i, (L i ∩ W).Nonempty → ∀ r,
          ∃ j, (L j ∩ L i ∩ W).Nonempty ∧ ¬ L j ⊆ R r := Iff.rfl

/-- A relatively totally dense family has dense union. -/
theorem IsTotallyDenseRel.dense_iUnion {Y : Type*} [TopologicalSpace Y] {ιL ιR : Type*}
    {L : ιL → Set Y} {R : ιR → Set Y} (hL : IsTotallyDenseRel L R) :
    Dense (⋃ i, L i) :=
  hL.1

/-- A family `L : ιL → Set Y` is *totally dense* if `⋃ i, L i` is dense in `Y` and for every open
`W ⊆ Y` and `i` with `(L i ∩ W).Nonempty`, the closure of `⋃ j (_ : (L j ∩ L i ∩ W).Nonempty), L j`
has nonempty interior in `Y`. -/
def IsTotallyDense {Y : Type*} [TopologicalSpace Y] {ιL : Type*} (L : ιL → Set Y) : Prop :=
  Dense (⋃ i, L i) ∧
    ∀ (W : Set Y), IsOpen W → ∀ i, (L i ∩ W).Nonempty →
      (interior (closure (⋃ (j : ιL) (_ : (L j ∩ L i ∩ W).Nonempty), L j))).Nonempty

/-- Characterization of `IsTotallyDense`. -/
theorem isTotallyDense_iff {Y : Type*} [TopologicalSpace Y] {ιL : Type*} {L : ιL → Set Y} :
    IsTotallyDense L ↔
      Dense (⋃ i, L i) ∧
        ∀ (W : Set Y), IsOpen W → ∀ i, (L i ∩ W).Nonempty →
          (interior (closure (⋃ (j : ιL) (_ : (L j ∩ L i ∩ W).Nonempty), L j))).Nonempty :=
  Iff.rfl

/-- A totally dense family has dense union. -/
theorem IsTotallyDense.dense_iUnion {Y : Type*} [TopologicalSpace Y] {ιL : Type*}
    {L : ιL → Set Y} (hL : IsTotallyDense L) : Dense (⋃ i, L i) :=
  hL.1

/-- Total density implies total density relative to any collection of closed nowhere dense sets. -/
theorem IsTotallyDense.isTotallyDenseRel {Y : Type*} [TopologicalSpace Y] {ιL ιR : Type*}
    {L : ιL → Set Y} (hL : IsTotallyDense L) (R : ιR → Set Y)
    (hR : ∀ r, IsClosed (R r) ∧ interior (R r) = ∅) : IsTotallyDenseRel L R := by
  refine ⟨hL.1, fun W hW i hi r ↦ ?_⟩
  obtain ⟨y, hy⟩ := hL.2 W hW i hi
  set U := interior (closure (⋃ (j : ιL) (_ : (L j ∩ L i ∩ W).Nonempty), L j))
  have hU_open : IsOpen U := isOpen_interior
  have hU_not_sub : ¬ U ⊆ R r := by
    intro hsub
    have : U ⊆ interior (R r) := interior_maximal hsub hU_open
    rw [(hR r).2] at this
    exact Set.notMem_empty y (this hy)
  obtain ⟨z, hzU, hzR⟩ := Set.not_subset.mp hU_not_sub
  have hV_open : IsOpen (U ∩ (R r)ᶜ) := hU_open.inter (hR r).1.isOpen_compl
  have hzV : z ∈ U ∩ (R r)ᶜ := ⟨hzU, hzR⟩
  have hcl : z ∈ closure (⋃ (j : ιL) (_ : (L j ∩ L i ∩ W).Nonempty), L j) :=
    interior_subset hzU
  obtain ⟨w, hwV, hwU⟩ := mem_closure_iff.mp hcl (U ∩ (R r)ᶜ) hV_open hzV
  simp only [Set.mem_iUnion, exists_prop] at hwU
  obtain ⟨j, hj_inter, hjw⟩ := hwU
  refine ⟨j, hj_inter, fun hsub ↦ hwV.2 (hsub hjw)⟩

/-- A family `L : ιL → Set Y` *respects* `R : ιR → Set Y` if whenever `L i ∩ R r` has nonempty
interior in the subspace topology of `L i`, we have `L i ⊆ R r`. -/
def Respects {Y : Type*} [TopologicalSpace Y] {ιL ιR : Type*}
    (L : ιL → Set Y) (R : ιR → Set Y) : Prop :=
  ∀ i r, (interior (Subtype.val ⁻¹' R r : Set (L i))).Nonempty → L i ⊆ R r

/-- Characterization of `Respects`. -/
theorem respects_iff {Y : Type*} [TopologicalSpace Y] {ιL ιR : Type*}
    {L : ιL → Set Y} {R : ιR → Set Y} :
    Respects L R ↔ ∀ i r, (interior (Subtype.val ⁻¹' R r : Set (L i))).Nonempty → L i ⊆ R r :=
  Iff.rfl

/-- Inclusion extraction from `Respects`. -/
theorem Respects.subset_of_nonempty_interior {Y : Type*} [TopologicalSpace Y] {ιL ιR : Type*}
    {L : ιL → Set Y} {R : ιR → Set Y} (h : Respects L R) {i : ιL} {r : ιR}
    (hint : (interior (Subtype.val ⁻¹' R r : Set (L i))).Nonempty) : L i ⊆ R r :=
  h i r hint

/-- A family `L : ιL → Set Y` is *aligned* with `𝒟 : DiophantineScheme X ι` via `φ : Y → X` if
every `φ '' L i` lies in the zero locus of some `𝒟.distFun s`. -/
def IsAligned {Y X ι ιL : Type*} (𝒟 : DiophantineScheme X ι) (φ : Y → X)
    (L : ιL → Set Y) : Prop :=
  ∀ i, ∃ s : ι, ∀ y ∈ L i, 𝒟.distFun s (φ y) = 0

/-- Characterization of `IsAligned`. -/
theorem isAligned_iff {Y X ι ιL : Type*} {𝒟 : DiophantineScheme X ι} {φ : Y → X}
    {L : ιL → Set Y} :
    IsAligned 𝒟 φ L ↔ ∀ i, ∃ s : ι, ∀ y ∈ L i, 𝒟.distFun s (φ y) = 0 := Iff.rfl

/-- Extracting an aligned index `s : ι` on the piece `L i`. -/
theorem IsAligned.exists_distFun_eq_zero {Y X ι ιL : Type*} {𝒟 : DiophantineScheme X ι}
    {φ : Y → X} {L : ιL → Set Y} (h : IsAligned 𝒟 φ L) (i : ιL) :
    ∃ s : ι, ∀ y ∈ L i, 𝒟.distFun s (φ y) = 0 :=
  h i

end Schemes

/-! ### Weighted uniform approximation, higher-order approximation, and k-singularity -/

section WeightedAndHigherOrder

/-- The weighted quasi-norm `‖x‖_α = max_i |x_i|^(1 / α_i)` on `Fin k → ℝ` (`0` when `k = 0`). -/
noncomputable def weightedNorm {k : ℕ} (α : Fin k → ℝ) (x : Fin k → ℝ) : ℝ :=
  if h : 0 < k then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
      (fun i ↦ |x i| ^ (α i)⁻¹)
  else 0

/-- The weighted quasi-norm is always nonnegative. -/
theorem weightedNorm_nonneg {k : ℕ} (α : Fin k → ℝ) (x : Fin k → ℝ) :
    0 ≤ weightedNorm α x := by
  by_cases h : 0 < k
  · simp only [weightedNorm, h, ↓reduceDIte]
    obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp h
    exact le_trans (Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.le_sup' (fun j ↦ |x j| ^ (α j)⁻¹) (Finset.mem_univ i))
  · simp [weightedNorm, h]

/-- In dimension `0`, the weighted quasi-norm is `0`. -/
@[simp]
theorem weightedNorm_zero_dim (α x : Fin 0 → ℝ) : weightedNorm α x = 0 := by
  simp [weightedNorm]

/-- Upper-bound characterization for `weightedNorm` in positive dimension. -/
theorem weightedNorm_le_iff {k : ℕ} (hk : 0 < k) {α : Fin k → ℝ} {x : Fin k → ℝ} {r : ℝ} :
    weightedNorm α x ≤ r ↔ ∀ i : Fin k, |x i| ^ (α i)⁻¹ ≤ r := by
  simp [weightedNorm, hk, Finset.sup'_le_iff]

/-- Every coordinate weighted power `|x i| ^ (α i)⁻¹` is bounded above by `weightedNorm α x`. -/
theorem rpow_inv_le_weightedNorm {k : ℕ} (α x : Fin k → ℝ) (i : Fin k) :
    |x i| ^ (α i)⁻¹ ≤ weightedNorm α x :=
  (weightedNorm_le_iff i.pos).mp le_rfl i

/-- The weighted quasi-norm of `0` vanishes whenever all weights are nonzero. -/
theorem weightedNorm_zero {k : ℕ} {α : Fin k → ℝ} (hα : ∀ i, α i ≠ 0) :
    weightedNorm α 0 = 0 := by
  by_cases hk : 0 < k
  · refine le_antisymm ?_ (weightedNorm_nonneg α 0)
    rw [weightedNorm_le_iff hk]
    intro i
    simp [Real.zero_rpow (inv_ne_zero (hα i))]
  · obtain rfl : k = 0 := by omega
    simp

/-- A vector has zero weighted quasi-norm if and only if it is zero, when all weights are
nonzero. -/
theorem weightedNorm_eq_zero_iff {k : ℕ} {α : Fin k → ℝ} (hα : ∀ i, α i ≠ 0) {x : Fin k → ℝ} :
    weightedNorm α x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    ext i
    have hle : |x i| ^ (α i)⁻¹ ≤ 0 := hx ▸ rpow_inv_le_weightedNorm α x i
    have heq : |x i| ^ (α i)⁻¹ = 0 := le_antisymm hle (Real.rpow_nonneg (abs_nonneg _) _)
    have habs : |x i| = 0 :=
      (Real.rpow_eq_zero (abs_nonneg _) (inv_ne_zero (hα i))).mp heq
    exact abs_eq_zero.mp habs
  · rintro rfl
    exact weightedNorm_zero hα

/-- For unit weights `α = 1`, `weightedNorm 1 x` coincides with the sup norm `‖x‖`. -/
theorem weightedNorm_one {k : ℕ} (x : Fin k → ℝ) : weightedNorm 1 x = ‖x‖ := by
  by_cases hk : 0 < k
  · refine le_antisymm ?_ ?_
    · rw [weightedNorm_le_iff hk]
      intro i
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    · rw [pi_norm_le_iff_of_nonneg (weightedNorm_nonneg 1 x)]
      intro i
      simpa [Real.norm_eq_abs] using rpow_inv_le_weightedNorm 1 x i
  · obtain rfl : k = 0 := by omega
    rw [Subsingleton.elim x 0, weightedNorm_zero_dim, norm_zero]

/-- A matrix `A : Matrix (Fin m) (Fin n) ℝ` is `(f, w)`-uniform (`A ∈ UA_{m,n}(f, w)`) for a
weight pair `w = (α, β)` with positive coordinates `α : Fin m → ℝ`, `β : Fin n → ℝ`. -/
def weightedUniformlyApprox (m n : ℕ) (f : ℝ → ℝ) (α : Fin m → ℝ) (β : Fin n → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t →
    ∃ (p : Fin m → ℤ) (q : Fin n → ℤ), q ≠ 0 ∧
      weightedNorm β (intVecToReal q) ≤ t ∧
      weightedNorm α (A *ᵥ intVecToReal q - intVecToReal p) ≤ f t}

/-- Membership characterization for `weightedUniformlyApprox`. -/
theorem mem_weightedUniformlyApprox {m n : ℕ} {f : ℝ → ℝ} {α : Fin m → ℝ} {β : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ weightedUniformlyApprox m n f α β ↔
      ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t →
        ∃ (p : Fin m → ℤ) (q : Fin n → ℤ), q ≠ 0 ∧
          weightedNorm β (intVecToReal q) ≤ t ∧
          weightedNorm α (A *ᵥ intVecToReal q - intVecToReal p) ≤ f t := Iff.rfl

/-- Monotonicity of `weightedUniformlyApprox m n` in the approximating function on `(0, ∞)`. -/
@[gcongr]
theorem weightedUniformlyApprox_mono {m n : ℕ} {f g : ℝ → ℝ} {α : Fin m → ℝ} {β : Fin n → ℝ}
    (hfg : ∀ t > 0, f t ≤ g t) :
    weightedUniformlyApprox m n f α β ⊆ weightedUniformlyApprox m n g α β := by
  rintro A ⟨t₀, ht₀⟩
  refine ⟨t₀, fun t ht htp ↦ ?_⟩
  obtain ⟨p, q, hq, hqn, hAp⟩ := ht₀ t ht htp
  exact ⟨p, q, hq, hqn, hAp.trans (hfg t htp)⟩

/-- With unit weights `α = 1`, `β = 1`, `weightedUniformlyApprox` reduces to `uniformlyApprox`. -/
theorem weightedUniformlyApprox_one_one (m n : ℕ) (f : ℝ → ℝ) :
    weightedUniformlyApprox m n f 1 1 = uniformlyApprox m n f := by
  ext A
  simp only [mem_weightedUniformlyApprox, mem_uniformlyApprox, weightedNorm_one]

/-- Totally irrational `(f, w)`-uniform `m × n` matrices `UA*_{m,n}(f, w)`. -/
def weightedUniformlyApproxStar (m n : ℕ) (f : ℝ → ℝ) (α : Fin m → ℝ) (β : Fin n → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A ∈ weightedUniformlyApprox m n f α β | IsTotallyIrrational A}

/-- Membership characterization for `weightedUniformlyApproxStar`. -/
theorem mem_weightedUniformlyApproxStar {m n : ℕ} {f : ℝ → ℝ} {α : Fin m → ℝ} {β : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ weightedUniformlyApproxStar m n f α β ↔
      A ∈ weightedUniformlyApprox m n f α β ∧ IsTotallyIrrational A := Iff.rfl

/-- Every matrix in `weightedUniformlyApproxStar` lies in `weightedUniformlyApprox`. -/
theorem weightedUniformlyApproxStar_subset (m n : ℕ) (f : ℝ → ℝ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) :
    weightedUniformlyApproxStar m n f α β ⊆ weightedUniformlyApprox m n f α β :=
  fun _ hA ↦ hA.1

/-- Monotonicity of `weightedUniformlyApproxStar m n` in the approximating function on `(0, ∞)`. -/
@[gcongr]
theorem weightedUniformlyApproxStar_mono {m n : ℕ} {f g : ℝ → ℝ}
    {α : Fin m → ℝ} {β : Fin n → ℝ} (hfg : ∀ t > 0, f t ≤ g t) :
    weightedUniformlyApproxStar m n f α β ⊆ weightedUniformlyApproxStar m n g α β :=
  fun _ ⟨hA, hirr⟩ ↦ ⟨weightedUniformlyApprox_mono hfg hA, hirr⟩

/-- With unit weights `α = 1`, `β = 1`, `weightedUniformlyApproxStar` reduces to
`uniformlyApproxStar`. -/
theorem weightedUniformlyApproxStar_one_one (m n : ℕ) (f : ℝ → ℝ) :
    weightedUniformlyApproxStar m n f 1 1 = uniformlyApproxStar m n f := by
  ext A
  simp only [mem_weightedUniformlyApproxStar, mem_uniformlyApproxStar,
    weightedUniformlyApprox_one_one]

/-- Uniformity with respect to a collection of weights `𝒲 ⊆ ℝ_{>0}^m × ℝ_{>0}^n` (`UA_{m,n}(f,
𝒲)`): the same `(p, q)` works simultaneously for all `(α, β) ∈ 𝒲`. -/
def setWeightedUniformlyApprox (m n : ℕ) (f : ℝ → ℝ)
    (𝒲 : Set ((Fin m → ℝ) × (Fin n → ℝ))) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t →
    ∃ (p : Fin m → ℤ) (q : Fin n → ℤ), q ≠ 0 ∧
      ∀ w ∈ 𝒲, weightedNorm w.2 (intVecToReal q) ≤ t ∧
        weightedNorm w.1 (A *ᵥ intVecToReal q - intVecToReal p) ≤ f t}

/-- Membership characterization for `setWeightedUniformlyApprox`. -/
theorem mem_setWeightedUniformlyApprox {m n : ℕ} {f : ℝ → ℝ}
    {𝒲 : Set ((Fin m → ℝ) × (Fin n → ℝ))} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ setWeightedUniformlyApprox m n f 𝒲 ↔
      ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t →
        ∃ (p : Fin m → ℤ) (q : Fin n → ℤ), q ≠ 0 ∧
          ∀ w ∈ 𝒲, weightedNorm w.2 (intVecToReal q) ≤ t ∧
            weightedNorm w.1 (A *ᵥ intVecToReal q - intVecToReal p) ≤ f t := Iff.rfl

/-- Monotonicity of `setWeightedUniformlyApprox m n` in the approximating function on `(0, ∞)`. -/
@[gcongr]
theorem setWeightedUniformlyApprox_mono {m n : ℕ} {f g : ℝ → ℝ}
    {𝒲 : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hfg : ∀ t > 0, f t ≤ g t) :
    setWeightedUniformlyApprox m n f 𝒲 ⊆ setWeightedUniformlyApprox m n g 𝒲 := by
  rintro A ⟨t₀, ht₀⟩
  refine ⟨t₀, fun t ht htp ↦ ?_⟩
  obtain ⟨p, q, hq, hw⟩ := ht₀ t ht htp
  exact ⟨p, q, hq, fun w hmw ↦ ⟨(hw w hmw).1, (hw w hmw).2.trans (hfg t htp)⟩⟩

/-- Higher-order uniform approximation `UA_{1,n}(f; g)`: `x : Fin n → ℝ` is `f`-uniform of order
`g` if for all sufficiently large `t > 0` there exist linearly independent `q₁, ..., q_g ∈ ℤ^n` and
`p₁, ..., p_g ∈ ℤ` with `‖q_i‖ ≤ t` and `|q_i · x - p_i| ≤ f t`. -/
def uniformlyApproxOrder (n g : ℕ) (f : ℝ → ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t →
    ∃ (p : Fin g → ℤ) (q : Fin g → Fin n → ℤ),
      LinearIndependent ℝ (fun i ↦ intVecToReal (q i)) ∧
      ∀ i : Fin g, ‖intVecToReal (q i)‖ ≤ t ∧
        |dotProduct (intVecToReal (q i)) x - (p i : ℝ)| ≤ f t}

/-- Membership characterization for `uniformlyApproxOrder`. -/
theorem mem_uniformlyApproxOrder {n g : ℕ} {f : ℝ → ℝ} {x : Fin n → ℝ} :
    x ∈ uniformlyApproxOrder n g f ↔
      ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t →
        ∃ (p : Fin g → ℤ) (q : Fin g → Fin n → ℤ),
          LinearIndependent ℝ (fun i ↦ intVecToReal (q i)) ∧
          ∀ i : Fin g, ‖intVecToReal (q i)‖ ≤ t ∧
            |dotProduct (intVecToReal (q i)) x - (p i : ℝ)| ≤ f t := Iff.rfl

/-- Monotonicity of `uniformlyApproxOrder n g` in the approximating function on `(0, ∞)`. -/
@[gcongr]
theorem uniformlyApproxOrder_mono {n g : ℕ} {f g' : ℝ → ℝ}
    (hfg : ∀ t > 0, f t ≤ g' t) :
    uniformlyApproxOrder n g f ⊆ uniformlyApproxOrder n g g' := by
  rintro x ⟨t₀, ht₀⟩
  refine ⟨t₀, fun t ht htp ↦ ?_⟩
  obtain ⟨p, q, hli, hq⟩ := ht₀ t ht htp
  exact ⟨p, q, hli, fun i ↦ ⟨(hq i).1, (hq i).2.trans (hfg t htp)⟩⟩

/-- Totally irrational `f`-uniform vectors of order `g` (`UA*_{1,n}(f; g)`). -/
def uniformlyApproxOrderStar (n g : ℕ) (f : ℝ → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ uniformlyApproxOrder n g f | IsTotallyIrrationalVec x}

/-- Membership characterization for `uniformlyApproxOrderStar`. -/
theorem mem_uniformlyApproxOrderStar {n g : ℕ} {f : ℝ → ℝ} {x : Fin n → ℝ} :
    x ∈ uniformlyApproxOrderStar n g f ↔
      x ∈ uniformlyApproxOrder n g f ∧ IsTotallyIrrationalVec x := Iff.rfl

/-- Every vector in `uniformlyApproxOrderStar` lies in `uniformlyApproxOrder`. -/
theorem uniformlyApproxOrderStar_subset (n g : ℕ) (f : ℝ → ℝ) :
    uniformlyApproxOrderStar n g f ⊆ uniformlyApproxOrder n g f :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `uniformlyApproxOrderStar n g` in the approximating function on `(0, ∞)`. -/
@[gcongr]
theorem uniformlyApproxOrderStar_mono {n g : ℕ} {f g' : ℝ → ℝ}
    (hfg : ∀ t > 0, f t ≤ g' t) :
    uniformlyApproxOrderStar n g f ⊆ uniformlyApproxOrderStar n g g' :=
  fun _ ⟨hx, hirr⟩ ↦ ⟨uniformlyApproxOrder_mono hfg hx, hirr⟩

/-- The dimension `N(k, n) = choose (k + n) n - 1` of the space of non-constant monomials of
degree at most `k` in `n` variables. -/
def monomialCount (k n : ℕ) : ℕ := Nat.choose (k + n) n - 1

/-- Explicit binomial formula for `monomialCount`. -/
theorem monomialCount_eq (k n : ℕ) : monomialCount k n = Nat.choose (k + n) n - 1 := by rfl

/-- For degree `0`, there are `0` non-constant monomials. -/
@[simp]
theorem monomialCount_zero_left (n : ℕ) : monomialCount 0 n = 0 := by
  simp [monomialCount]

/-- For `0` variables, there are `0` non-constant monomials. -/
@[simp]
theorem monomialCount_zero_right (k : ℕ) : monomialCount k 0 = 0 := by
  simp [monomialCount]

/-- For degree `1` in `n` variables, there are `n` non-constant monomials. -/
@[simp]
theorem monomialCount_one_left (n : ℕ) : monomialCount 1 n = n := by
  simp [monomialCount, add_comm 1 n, Nat.choose_succ_self_right]

/-- The height `H(P)` of `P : MvPolynomial (Fin n) ℤ`, defined as the maximum of the absolute
values of its coefficients. -/
def polyHeight {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : ℕ :=
  P.support.sup (fun m ↦ (P.coeff m).natAbs)

/-- Explicit support-supremum formula for `polyHeight`. -/
theorem polyHeight_eq {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    polyHeight P = P.support.sup (fun m ↦ (P.coeff m).natAbs) := by rfl

/-- Every coefficient of `P : MvPolynomial (Fin n) ℤ` has `natAbs` bounded by `polyHeight P`. -/
theorem coeff_natAbs_le_polyHeight {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (m : Fin n →₀ ℕ) :
    (P.coeff m).natAbs ≤ polyHeight P := by
  by_cases hm : m ∈ P.support
  · exact Finset.le_sup (f := fun m ↦ (P.coeff m).natAbs) hm
  · simp [MvPolynomial.notMem_support_iff.mp hm]

/-- Real absolute value bound on coefficients of `P` in terms of `polyHeight P`. -/
theorem coeff_abs_le_polyHeight {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (m : Fin n →₀ ℕ) :
    |(P.coeff m : ℝ)| ≤ polyHeight P := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast coeff_natAbs_le_polyHeight P m

/-- Upper-bound characterization of `polyHeight`: `polyHeight P ≤ M` if and only if every
coefficient of `P` has `natAbs` at most `M`. -/
theorem polyHeight_le_iff {n : ℕ} {P : MvPolynomial (Fin n) ℤ} {M : ℕ} :
    polyHeight P ≤ M ↔ ∀ m : Fin n →₀ ℕ, (P.coeff m).natAbs ≤ M :=
  ⟨fun h m ↦ (coeff_natAbs_le_polyHeight P m).trans h, fun h ↦ Finset.sup_le fun m _ ↦ h m⟩

/-- The zero polynomial has height `0`. -/
@[simp]
theorem polyHeight_zero {n : ℕ} : polyHeight (0 : MvPolynomial (Fin n) ℤ) = 0 := by
  simp [polyHeight]

/-- Negating a polynomial preserves its height. -/
@[simp]
theorem polyHeight_neg {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    polyHeight (-P) = polyHeight P := by
  refine le_antisymm ?_ ?_ <;> rw [polyHeight_le_iff] <;> intro m
  · simpa using coeff_natAbs_le_polyHeight P m
  · simpa using coeff_natAbs_le_polyHeight (-P) m

/-- Triangle inequality for `polyHeight`. -/
theorem polyHeight_add_le {n : ℕ} (P Q : MvPolynomial (Fin n) ℤ) :
    polyHeight (P + Q) ≤ polyHeight P + polyHeight Q := by
  rw [polyHeight_le_iff]
  intro m
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  exact (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (coeff_natAbs_le_polyHeight P m) (coeff_natAbs_le_polyHeight Q m))

/-- An integer multivariate polynomial has height `0` if and only if it is zero. -/
@[simp]
theorem polyHeight_eq_zero_iff {n : ℕ} {P : MvPolynomial (Fin n) ℤ} :
    polyHeight P = 0 ↔ P = 0 := by
  constructor
  · intro h
    ext m
    have := (coeff_natAbs_le_polyHeight P m).trans_eq h
    simp [Int.natAbs_eq_zero.mp (Nat.le_zero.mp this)]
  · rintro rfl
    exact polyHeight_zero

/-- An integer multivariate polynomial has positive height if and only if it is nonzero. -/
@[simp]
theorem polyHeight_pos_iff {n : ℕ} {P : MvPolynomial (Fin n) ℤ} :
    0 < polyHeight P ↔ P ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, polyHeight_eq_zero_iff]

/-- A vector `x : Fin n → ℝ` is *`f`-uniform of degree `k`* if for all sufficiently large `t > 0`
there exists a nonzero polynomial `P ∈ ℤ[X_1, ..., X_n]` of total degree `≤ k` and height
`(polyHeight P : ℝ) ≤ t` such that `|P(x)| ≤ f t`. -/
def uniformlyApproxDeg (n k : ℕ) (f : ℝ → ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t →
    ∃ P : MvPolynomial (Fin n) ℤ, P ≠ 0 ∧ P.totalDegree ≤ k ∧
      (polyHeight P : ℝ) ≤ t ∧
      |MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) P)| ≤ f t}

/-- Membership characterization for `uniformlyApproxDeg`. -/
theorem mem_uniformlyApproxDeg {n k : ℕ} {f : ℝ → ℝ} {x : Fin n → ℝ} :
    x ∈ uniformlyApproxDeg n k f ↔
      ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t →
        ∃ P : MvPolynomial (Fin n) ℤ, P ≠ 0 ∧ P.totalDegree ≤ k ∧
          (polyHeight P : ℝ) ≤ t ∧
          |MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) P)| ≤ f t := Iff.rfl

/-- Monotonicity of `uniformlyApproxDeg n k` in the approximating function on `(0, ∞)`. -/
@[gcongr]
theorem uniformlyApproxDeg_mono {n k : ℕ} {f g : ℝ → ℝ}
    (hfg : ∀ t > 0, f t ≤ g t) :
    uniformlyApproxDeg n k f ⊆ uniformlyApproxDeg n k g := by
  rintro x ⟨t₀, ht₀⟩
  refine ⟨t₀, fun t ht htp ↦ ?_⟩
  obtain ⟨P, hP, hdeg, hH, hval⟩ := ht₀ t ht htp
  exact ⟨P, hP, hdeg, hH, hval.trans (hfg t htp)⟩

/-- A vector `x : Fin n → ℝ` is *`k`-singular* if for every `ε > 0`, `x` is
`(t ↦ ε * t ^ (-(monomialCount k n : ℝ)))`-uniform of degree `k`. -/
def IsKSingular {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ ε > 0, x ∈ uniformlyApproxDeg n k (fun t ↦ ε * t ^ (-(monomialCount k n : ℝ)))

/-- Characterization of `IsKSingular`. -/
theorem isKSingular_iff {n : ℕ} {k : ℕ} {x : Fin n → ℝ} :
    IsKSingular k x ↔
      ∀ ε > 0, x ∈ uniformlyApproxDeg n k (fun t ↦ ε * t ^ (-(monomialCount k n : ℝ))) :=
  Iff.rfl

/-- Extracting membership in `uniformlyApproxDeg` from `k`-singularity at tolerance `ε > 0`. -/
theorem IsKSingular.mem_uniformlyApproxDeg {n k : ℕ} {x : Fin n → ℝ} (hx : IsKSingular k x)
    {ε : ℝ} (hε : 0 < ε) :
    x ∈ uniformlyApproxDeg n k (fun t ↦ ε * t ^ (-(monomialCount k n : ℝ))) :=
  hx ε hε

/-- A vector `x : Fin n → ℝ` is *`k`-algebraic* if it is a root of a nonzero integer polynomial of
total degree `k`. -/
def IsKAlgebraic {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin n) ℤ, P ≠ 0 ∧ P.totalDegree = k ∧
    MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) P) = 0

/-- Characterization of `IsKAlgebraic`. -/
theorem isKAlgebraic_iff {n k : ℕ} {x : Fin n → ℝ} :
    IsKAlgebraic k x ↔
      ∃ P : MvPolynomial (Fin n) ℤ, P ≠ 0 ∧ P.totalDegree = k ∧
        MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) P) = 0 := Iff.rfl

/-- A vector `x : Fin n → ℝ` is *algebraic* if it is `k`-algebraic for some `k`. -/
def IsAlgebraic {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin n) ℤ, P ≠ 0 ∧
    MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) P) = 0

/-- Characterization of `IsAlgebraic`. -/
theorem isAlgebraic_iff {n : ℕ} {x : Fin n → ℝ} :
    IsAlgebraic x ↔
      ∃ P : MvPolynomial (Fin n) ℤ, P ≠ 0 ∧
        MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) P) = 0 := Iff.rfl

/-- A vector `x : Fin n → ℝ` is algebraic if and only if it is `k`-algebraic for some `k`. -/
theorem isAlgebraic_iff_exists_isKAlgebraic {n : ℕ} {x : Fin n → ℝ} :
    IsAlgebraic x ↔ ∃ k, IsKAlgebraic k x :=
  ⟨fun ⟨P, hP, h0⟩ ↦ ⟨P.totalDegree, P, hP, rfl, h0⟩,
   fun ⟨_, P, hP, _, h0⟩ ↦ ⟨P, hP, h0⟩⟩

end WeightedAndHigherOrder

-- Non-vacuity and sharpness sanity checks on concrete carriers.
example : IsDiophantineScheme (stdDiophantineScheme 2 3) := isDiophantineScheme_std 2 3

example : IsRationalAffineHyperplane (rationalHyperplane (0 : ℤ) (![1, 0] : Fin 2 → ℤ)) :=
  IsRationalAffineHyperplane.rationalHyperplane 0 (fun h ↦ by simpa using congrFun h 0)

example : ¬ IsTotallyIrrational (0 : Matrix (Fin 1) (Fin 1) ℝ) :=
  fun h ↦ h.sum_mul_ne 0 one_ne_zero (by simp)

end PaperLib.DiophantineApproximation
