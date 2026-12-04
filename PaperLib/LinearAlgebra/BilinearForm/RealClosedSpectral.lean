/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import PaperLib.LinearAlgebra.SesquilinearForm.PosDef
public import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
public import TauCeti.FieldTheory.RealClosure.Sqrt

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Spectral Theorem and Rayleigh Quotients over Real Closed Fields

Over an arbitrary real closed field `K` (where metric completeness and unit-sphere compactness are
unavailable), this module develops, unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), the induced `K`-valued bilinear seminorm, reality of
characteristic roots via `QuadraticAlgebra K (-1) 0`, the finite-dimensional sorted orthonormal
spectral theorem, orthogonal-complement Rayleigh-quotient bounds, and sharpness counterexamples for
endomorphisms self-adjoint with respect to a positive definite symmetric `K`-bilinear form:

1. **Algebraic Cauchy–Schwarz and `nonnegSqrt` seminorm**: squared Cauchy–Schwarz and isotropic
   kernel characterization over strictly linearly ordered commutative rings, together with the
   `K`-valued seminorm `LinearMap.IsPosSemidef.bilinNorm` (`u ↦ √(B u u)` via
   `TauCeti.RealClosure.nonnegSqrt`), absolute homogeneity, Cauchy–Schwarz, subadditivity, and
   point separation under `LinearMap.IsPosDef`.
2. **Reality of characteristic roots and unit eigenvectors**: over `QuadraticAlgebra K (-1) 0`,
   every root of `T.charpoly` has zero imaginary part, `T.charpoly` splits completely in `K[X]`, and
   every nontrivial finite-dimensional space admits a `B`-unit eigenvector of `T`.
3. **Sorted orthonormal spectral decomposition**: `LinearMap.IsPosDef.eigenvalues` (monotone on
   `Fin (Module.finrank K V)`) and `LinearMap.IsPosDef.eigenbasis` (`B`-orthonormal eigenbasis of
   `T`), Fourier coordinate and Parseval expansions, characteristic-polynomial and trace formulas,
   and equality of geometric and algebraic multiplicities.
4. **Rayleigh quotient and variational bounds**: scale invariance of `LinearMap.rayleighQuotient`,
   evaluation on `eigenbasis`, and `IsLeast` / `IsGreatest` characterizations of the `k`-th
   eigenvalue on the `B`-orthogonal complements of the lower and upper spectral subspaces.
5. **Weighted witness and hypothesis-sharpness counterexamples**: a non-Euclidean weighted witness
   on `Fin 2 → K` over any real closed field `K` with irrational eigenvalues `1 ∓ √2`, paired with
   the symmetric reflection `Matrix.of ![![1, 1], ![1, -1]]` over `ℚ` (`¬ IsRealClosed ℚ`) and the
   skew-symmetric rotation `Matrix.of ![![0, -1], ![1, 0]]` over `ℝ` (`¬ IsAdjointPair`).

## Main definitions

* `LinearMap.IsPosSemidef.bilinNorm`: the `K`-valued seminorm `u ↦ √(B u u)` induced by a positive
  semidefinite symmetric bilinear form over a real closed field `K`.
* `LinearMap.IsPosDef.eigenvalues`, `LinearMap.IsPosDef.eigenbasis`: the nondecreasing eigenvalue
  tuple and matching `B`-orthonormal eigenbasis of a `B`-self-adjoint endomorphism.
* `LinearMap.rayleighQuotient`: the Rayleigh quotient `B (T u) u / B u u`.
* `LinearMap.weightedRCFBilinFinTwo`, `LinearMap.weightedRCFSymmEndFinTwo`,
  `LinearMap.ratReflectionMatrix`, `LinearMap.realRotationMatrix`: concrete weighted real-closed
  witness and sharpness counterexample operators.

## Main results

* `LinearMap.IsPosSemidef.sq_apply_le_mul_self`,
  `LinearMap.IsPosSemidef.bilin_self_eq_zero_iff_mem_ker`, `LinearMap.IsPosSemidef.bilinNorm_smul`,
  `LinearMap.IsPosSemidef.abs_apply_le_mul_bilinNorm`, `LinearMap.IsPosSemidef.bilinNorm_add_le`,
  `LinearMap.IsPosDef.bilinNorm_eq_zero_iff`, `LinearMap.IsPosDef.bilinNorm_pos_of_ne_zero`:
  algebraic Cauchy–Schwarz inequality and `K`-valued `nonnegSqrt` seminorm API.
* `LinearMap.IsPosDef.im_eq_zero_of_isRoot_charpoly`, `LinearMap.IsPosDef.splits_charpoly`,
  `LinearMap.IsPosDef.exists_unit_eigenvector`: reality of roots in `QuadraticAlgebra K (-1) 0`,
  linear splitting of `T.charpoly`, and existence of `B`-unit eigenvectors.
* `LinearMap.IsPosDef.monotone_eigenvalues`, `LinearMap.IsPosDef.eigenbasis_apply_bilin`,
  `LinearMap.IsPosDef.apply_eigenbasis`, `LinearMap.IsPosDef.eq_sum_bilin_smul_eigenbasis`,
  `LinearMap.IsPosDef.bilin_eq_sum_mul`, `LinearMap.IsPosDef.bilin_apply_operator_eq_sum`,
  `LinearMap.IsPosDef.charpoly_eq_prod_eigenvalues`, `LinearMap.IsPosDef.trace_eq_sum_eigenvalues`,
  `LinearMap.IsPosDef.hasEigenvalue_iff_exists_eigenvalues`,
  `LinearMap.IsPosDef.finrank_eigenspace_eq_count`,
  `LinearMap.IsPosDef.finrank_eigenspace_eq_rootMultiplicity`: sorted orthonormal spectral theorem
  and multiplicity dictionary.
* `LinearMap.rayleighQuotient_smul`, `LinearMap.IsPosDef.rayleighQuotient_eigenbasis`,
  `LinearMap.IsPosDef.eigenvalues_le_rayleighQuotient_of_orthogonal_lt`,
  `LinearMap.IsPosDef.rayleighQuotient_le_eigenvalues_of_orthogonal_gt`,
  `LinearMap.IsPosDef.isLeast_rayleighQuotient_orthogonal_lt`,
  `LinearMap.IsPosDef.isGreatest_rayleighQuotient_orthogonal_gt`: Rayleigh quotient and
  orthogonal-complement variational bounds.
* `LinearMap.eigenvalues_weightedRCFSymmEndFinTwo`, `LinearMap.not_isRealClosed_rat`,
  `LinearMap.not_hasEigenvalue_ratReflectionMatrix`,
  `LinearMap.not_hasEigenvalue_realRotationMatrix`: weighted real-closed witness and sharpness
  counterexamples.

## References

* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete **36**, Springer-Verlag, Berlin, 1998, `doi:10.1007/978-3-662-03718-8`.
* N. Bourbaki, *Algèbre. Chapitre IX*, Springer, Berlin, 2007, ISBN `978-3-540-35338-6`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.

## Tags

real closed field, bilinear form, spectral theorem, Rayleigh quotient, Cauchy–Schwarz inequality
-/

public section

open LinearMap (BilinForm)
open Module Polynomial
open scoped TensorProduct TauCeti.RealClosure

namespace LinearMap

/-! ### Part 1: Algebraic Cauchy–Schwarz and the `nonnegSqrt` Seminorm -/

section OrderedCommRing

variable {R V : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V] {B : BilinForm R V}

/-- **Algebraic Cauchy–Schwarz inequality**: for any positive semidefinite symmetric bilinear form
`B : BilinForm R V` over a strictly linearly ordered commutative ring `R`,
`(B u v) ^ 2 ≤ B u u * B v v` for all `u, v : V`. -/
theorem IsPosSemidef.sq_apply_le_mul_self (hB : LinearMap.IsPosSemidef B) (u v : V) :
    (B u v) ^ 2 ≤ B u u * B v v :=
  B.apply_sq_le_of_symm hB.isNonneg.nonneg hB.isSymm u v

/-- For a positive semidefinite symmetric bilinear form `B : BilinForm R V` over a strictly linearly
ordered commutative ring `R`, `B u u = 0` holds if and only if `u ∈ LinearMap.ker B`. -/
theorem IsPosSemidef.bilin_self_eq_zero_iff_mem_ker (hB : LinearMap.IsPosSemidef B) {u : V} :
    B u u = 0 ↔ u ∈ LinearMap.ker B :=
  B.apply_apply_same_eq_zero_iff hB.isNonneg.nonneg hB.isSymm

end OrderedCommRing

section RealClosedNorm

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [AddCommGroup V] [Module K V] {B : BilinForm K V}

/-- The `K`-valued seminorm `u ↦ √(B u u)` induced by a positive semidefinite symmetric bilinear
form `B : BilinForm K V` over a real closed field `K`, defined via
`TauCeti.RealClosure.nonnegSqrt`. -/
@[expose] noncomputable def IsPosSemidef.bilinNorm (hB : LinearMap.IsPosSemidef B) (u : V) : K :=
  TauCeti.RealClosure.nonnegSqrt (hB.isNonneg.nonneg u)

/-- Unfolding formula for `LinearMap.IsPosSemidef.bilinNorm`. -/
theorem IsPosSemidef.bilinNorm_def (hB : LinearMap.IsPosSemidef B) :
    hB.bilinNorm = fun u ↦ TauCeti.RealClosure.nonnegSqrt (hB.isNonneg.nonneg u) :=
  rfl

@[grind =]
theorem IsPosSemidef.bilinNorm_apply (hB : LinearMap.IsPosSemidef B) (u : V) :
    hB.bilinNorm u = TauCeti.RealClosure.nonnegSqrt (hB.isNonneg.nonneg u) :=
  rfl

/-- `hB.bilinNorm u` is nonnegative for every `u : V`. -/
theorem IsPosSemidef.bilinNorm_nonneg (hB : LinearMap.IsPosSemidef B) (u : V) :
    0 ≤ hB.bilinNorm u :=
  TauCeti.RealClosure.nonnegSqrt_nonneg (hB.isNonneg.nonneg u)

/-- Squaring `hB.bilinNorm u` recovers the diagonal pairing `B u u`. -/
@[simp, grind =]
theorem IsPosSemidef.sq_bilinNorm (hB : LinearMap.IsPosSemidef B) (u : V) :
    hB.bilinNorm u ^ 2 = B u u :=
  TauCeti.RealClosure.sq_nonnegSqrt (hB.isNonneg.nonneg u)

@[simp, grind =]
theorem IsPosSemidef.bilinNorm_zero (hB : LinearMap.IsPosSemidef B) :
    hB.bilinNorm 0 = 0 :=
  (sq_eq_sq₀ (hB.bilinNorm_nonneg 0) le_rfl).mp (by simp)

@[simp, grind =]
theorem IsPosSemidef.bilinNorm_neg (hB : LinearMap.IsPosSemidef B) (u : V) :
    hB.bilinNorm (-u) = hB.bilinNorm u :=
  (sq_eq_sq₀ (hB.bilinNorm_nonneg (-u)) (hB.bilinNorm_nonneg u)).mp (by simp)

/-- Absolute scalar homogeneity of `hB.bilinNorm`: `hB.bilinNorm (c • u) = |c| * hB.bilinNorm u`. -/
theorem IsPosSemidef.bilinNorm_smul (hB : LinearMap.IsPosSemidef B) (c : K) (u : V) :
    hB.bilinNorm (c • u) = |c| * hB.bilinNorm u := by
  refine (sq_eq_sq₀ (hB.bilinNorm_nonneg (c • u))
    (mul_nonneg (abs_nonneg c) (hB.bilinNorm_nonneg u))).mp ?_
  rw [hB.sq_bilinNorm, mul_pow, sq_abs, hB.sq_bilinNorm]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Cauchy–Schwarz inequality in `bilinNorm` form**: `|B u v| ≤ hB.bilinNorm u * hB.bilinNorm v`
for all `u, v : V`. -/
theorem IsPosSemidef.abs_apply_le_mul_bilinNorm (hB : LinearMap.IsPosSemidef B) (u v : V) :
    |B u v| ≤ hB.bilinNorm u * hB.bilinNorm v := by
  refine (sq_le_sq₀ (abs_nonneg (B u v))
    (mul_nonneg (hB.bilinNorm_nonneg u) (hB.bilinNorm_nonneg v))).mp ?_
  rw [sq_abs, mul_pow, hB.sq_bilinNorm, hB.sq_bilinNorm]
  exact hB.sq_apply_le_mul_self u v

/-- **Triangle inequality for `bilinNorm`**:
`hB.bilinNorm (u + v) ≤ hB.bilinNorm u + hB.bilinNorm v` for all `u, v : V`. -/
theorem IsPosSemidef.bilinNorm_add_le (hB : LinearMap.IsPosSemidef B) (u v : V) :
    hB.bilinNorm (u + v) ≤ hB.bilinNorm u + hB.bilinNorm v := by
  refine (sq_le_sq₀ (hB.bilinNorm_nonneg (u + v))
    (add_nonneg (hB.bilinNorm_nonneg u) (hB.bilinNorm_nonneg v))).mp ?_
  have hsymm : B v u = B u v := hB.isSymm.eq v u
  have hcs : B u v ≤ hB.bilinNorm u * hB.bilinNorm v :=
    (le_abs_self (B u v)).trans (hB.abs_apply_le_mul_bilinNorm u v)
  calc hB.bilinNorm (u + v) ^ 2
      = B (u + v) (u + v) := hB.sq_bilinNorm (u + v)
    _ = B u u + 2 * B u v + B v v := by
        simp only [map_add, LinearMap.add_apply, hsymm]; ring
    _ = hB.bilinNorm u ^ 2 + 2 * B u v + hB.bilinNorm v ^ 2 := by
        rw [hB.sq_bilinNorm, hB.sq_bilinNorm]
    _ ≤ hB.bilinNorm u ^ 2 + 2 * (hB.bilinNorm u * hB.bilinNorm v) + hB.bilinNorm v ^ 2 := by
        linarith
    _ = (hB.bilinNorm u + hB.bilinNorm v) ^ 2 := by ring

/-- The seminorm `hB.bilinNorm u` vanishes if and only if `u ∈ LinearMap.ker B`. -/
theorem IsPosSemidef.bilinNorm_eq_zero_iff_mem_ker (hB : LinearMap.IsPosSemidef B) {u : V} :
    hB.bilinNorm u = 0 ↔ u ∈ LinearMap.ker B := by
  rw [← sq_eq_zero_iff, hB.sq_bilinNorm, hB.bilin_self_eq_zero_iff_mem_ker]

/-- When `B` is strictly positive definite, `hB.isPosSemidef.bilinNorm u = 0` holds if and only if
`u = 0`. -/
@[grind =]
theorem IsPosDef.bilinNorm_eq_zero_iff (hB : B.IsPosDef) {u : V} :
    hB.isPosSemidef.bilinNorm u = 0 ↔ u = 0 := by
  rw [← sq_eq_zero_iff, hB.isPosSemidef.sq_bilinNorm, hB.apply_self_eq_zero_iff]

/-- When `B` is strictly positive definite, every nonzero vector has strictly positive
`bilinNorm`. -/
theorem IsPosDef.bilinNorm_pos_of_ne_zero (hB : B.IsPosDef) {u : V} (hu : u ≠ 0) :
    0 < hB.isPosSemidef.bilinNorm u :=
  lt_of_le_of_ne (hB.isPosSemidef.bilinNorm_nonneg u)
    (Ne.symm (hB.bilinNorm_eq_zero_iff.not.mpr hu))

end RealClosedNorm

/-! ### Part 2: Reality of `charpoly` Roots and Unit Eigenvectors via `QuadraticAlgebra K (-1) 0` -/

section EigenvalueExistence

section QuadTensor

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private noncomputable def quadReTensor :
    QuadraticAlgebra K (-1) 0 ⊗[K] V →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap ∘ₗ LinearMap.rTensor V (QuadraticAlgebra.reₗ (-1) 0)

private noncomputable def quadImTensor :
    QuadraticAlgebra K (-1) 0 ⊗[K] V →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap ∘ₗ LinearMap.rTensor V (QuadraticAlgebra.imₗ (-1) 0)

private lemma eq_one_tmul_add_omega_tmul (w : QuadraticAlgebra K (-1) 0 ⊗[K] V) :
    w = (1 : QuadraticAlgebra K (-1) 0) ⊗ₜ[K] quadReTensor w +
      QuadraticAlgebra.omega ⊗ₜ[K] quadImTensor w := by
  induction w using TensorProduct.inductionOn with
  | tmul z v =>
    simp only [quadReTensor, quadImTensor, coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      rTensor_tmul, QuadraticAlgebra.reₗ_apply, QuadraticAlgebra.imₗ_apply, TensorProduct.lid_tmul,
      TensorProduct.tmul_smul]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul,
      QuadraticAlgebra.re_smul_add_im_smul z]
  | add w₁ w₂ hw₁ hw₂ =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    conv_lhs => rw [hw₁, hw₂]
    abel

end QuadTensor

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {B : BilinForm K V}

/-- Let `B` be a positive definite symmetric bilinear form on a finite-dimensional `K`-vector space
`V` over a real closed field `K`, and let `T : Module.End K V` be `B`-self-adjoint. Every root
`z : QuadraticAlgebra K (-1) 0` of `T.charpoly.map (algebraMap K (QuadraticAlgebra K (-1) 0))` has
zero imaginary part `z.im = 0`. -/
theorem IsPosDef.im_eq_zero_of_isRoot_charpoly (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) {z : QuadraticAlgebra K (-1) 0}
    (hz : (T.charpoly.map (algebraMap K (QuadraticAlgebra K (-1) 0))).IsRoot z) :
    z.im = 0 := by
  -- Step 1: Base-change to `K[i]` and decompose a nonzero eigenvector `w = 1 ⊗ x + i ⊗ y`.
  let C := QuadraticAlgebra K (-1) 0
  have hroot : (T.baseChange C).charpoly.IsRoot z := by rwa [LinearMap.charpoly_baseChange]
  have heig : Module.End.HasEigenvalue (T.baseChange C) z :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (T.baseChange C) z).mpr hroot
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Module.End.hasEigenvalue_iff.mp heig)
  have hw_eq : (T.baseChange C) w = z • w := Module.End.mem_eigenspace_iff.mp hw_mem
  set x : V := quadReTensor w
  set y : V := quadImTensor w
  have hw_decomp : w = (1 : C) ⊗ₜ[K] x + QuadraticAlgebra.omega ⊗ₜ[K] y :=
    eq_one_tmul_add_omega_tmul w
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h0
    exact hw_ne (by simp [hw_decomp, h0.1, h0.2])
  -- Step 2: Compare `1`- and `i`-components of `T_{K[i]} w = z • w`.
  have hTw : (T.baseChange C) w = (1 : C) ⊗ₜ[K] T x + QuadraticAlgebra.omega ⊗ₜ[K] T y := by
    rw [hw_decomp, map_add, baseChange_tmul, baseChange_tmul]
  have hzw : z • w = z ⊗ₜ[K] x + (z * QuadraticAlgebra.omega) ⊗ₜ[K] y := by
    rw [hw_decomp, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
      smul_eq_mul, mul_one]
  have hTx : T x = z.re • x - z.im • y := by
    have hre := congr_arg (quadReTensor (K := K) (V := V)) (hTw.symm.trans (hw_eq.trans hzw))
    simpa [quadReTensor, QuadraticAlgebra.omega, sub_eq_add_neg,
      QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega] using hre
  have hTy : T y = z.im • x + z.re • y := by
    have him := congr_arg (quadImTensor (K := K) (V := V)) (hTw.symm.trans (hw_eq.trans hzw))
    simpa [quadImTensor, QuadraticAlgebra.omega,
      QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega] using him
  -- Step 3: Apply `B`-self-adjointness and positive definiteness to force `z.im = 0`.
  have hadj := hT x y
  rw [hTx, hTy] at hadj
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    at hadj
  have hprod : z.im * (B x x + B y y) = 0 := by linear_combination -hadj
  have hsum_pos : 0 < B x x + B y y := by
    rcases hxy_ne with hx | hy
    · exact add_pos_of_pos_of_nonneg (hB.pos_of_ne_zero hx) (hB.isNonneg.nonneg y)
    · exact add_pos_of_nonneg_of_pos (hB.isNonneg.nonneg x) (hB.pos_of_ne_zero hy)
  exact (mul_eq_zero.mp hprod).resolve_right hsum_pos.ne'

/-- Over a real closed field `K`, the characteristic polynomial of any `B`-self-adjoint endomorphism
`T : Module.End K V` with respect to a positive definite form `B` splits completely in `K[X]`. -/
theorem IsPosDef.splits_charpoly (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) : T.charpoly.Splits := by
  let QC := QuadraticAlgebra K (-1) 0
  let pC : QC[X] := T.charpoly.map (algebraMap K QC)
  have hpC_monic : pC.Monic := T.charpoly_monic.map (algebraMap K QC)
  have hpC_prod : pC = (pC.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits pC).eq_prod_roots_of_monic hpC_monic
  let m : Multiset K := pC.roots.map QuadraticAlgebra.re
  have hroots_eq : pC.roots.map (X - C ·) =
      (m.map (X - C ·)).map (Polynomial.map (algebraMap K QC)) := by
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    have hzim : z.im = 0 :=
      hB.im_eq_zero_of_isRoot_charpoly hT (Polynomial.isRoot_of_mem_roots hz)
    have hz_eq : algebraMap K QC z.re = z := by
      ext
      · rfl
      · exact hzim.symm
    simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C, hz_eq]
  have hp_eq : T.charpoly = (m.map (X - C ·)).prod := by
    refine Polynomial.map_injective (algebraMap K QC) QuadraticAlgebra.algebraMap_injective ?_
    rw [Polynomial.map_multiset_prod, ← hroots_eq, ← hpC_prod]
  exact splits_iff_exists_multiset.mpr ⟨m, by rw [T.charpoly_monic.leadingCoeff, C_1, one_mul,
    hp_eq]⟩

/-- On any nontrivial finite-dimensional positive definite bilinear space `(V, B)` over a real
closed field `K`, every `B`-self-adjoint endomorphism `T` admits an eigenvalue `μ : K` and a
`B`-unit eigenvector `v : V` (`B v v = 1` and `T v = μ • v`). -/
theorem IsPosDef.exists_unit_eigenvector [Nontrivial V] (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) :
    ∃ μ : K, ∃ v : V, B v v = 1 ∧ T v = μ • v := by
  have hdeg : T.charpoly.degree ≠ 0 := by
    apply ne_of_gt
    rw [Polynomial.degree_eq_natDegree T.charpoly_monic.ne_zero, T.charpoly_natDegree]
    exact Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨μ, hμ⟩ := (hB.splits_charpoly hT).exists_eval_eq_zero hdeg
  have heig : Module.End.HasEigenvalue T μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).mpr hμ
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Module.End.hasEigenvalue_iff.mp heig)
  set r : K := hB.isPosSemidef.bilinNorm w
  have hr_ne : r ≠ 0 := (hB.bilinNorm_pos_of_ne_zero hw_ne).ne'
  refine ⟨μ, r⁻¹ • w, ?_, ?_⟩
  · have hsq : B w w = r ^ 2 := (hB.isPosSemidef.sq_bilinNorm w).symm
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hsq]
    field_simp
  · rw [map_smul, Module.End.mem_eigenspace_iff.mp hw_mem, smul_comm]

end EigenvalueExistence

/-! ### Part 3: Sorted Orthonormal Spectral Decomposition -/

section SpectralDecomposition

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {B : BilinForm K V}

private lemma exists_orthonormal_eigenbasis_aux :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      {B' : BilinForm K W}, B'.IsPosDef → ∀ {T' : Module.End K W},
      IsAdjointPair B' B' T' T' → Module.finrank K W = n →
      ∃ (μ : Fin n → K) (b : Module.Basis (Fin n) K W),
        (∀ i j, B' (b i) (b j) = if i = j then 1 else 0) ∧
        (∀ i, T' (b i) = μ i • b i)
  | 0, W, _, _, _, B', _, T', _, hn => by
    have hli : LinearIndependent K (Fin.elim0 : Fin 0 → W) := linearIndependent_empty_type
    refine ⟨Fin.elim0,
      basisOfLinearIndependentOfCardEqFinrank' Fin.elim0 hli (by simp [hn]),
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1, W, _, _, _, B', hB', T', hT', hn => by
    -- Step 1: Extract a `B'`-unit eigenvector `v` and restrict `B'`, `T'` to `(K ∙ v)⊥`.
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hn]; exact Nat.succ_pos n)
    obtain ⟨μ₀, v, hv_unit, hv_eig⟩ := hB'.exists_unit_eigenvector hT'
    have hv_bilin_ne : B' v v ≠ 0 := by simp [hv_unit]
    have hv_ne : v ≠ 0 := B'.ne_zero_of_not_isOrtho_self v hv_bilin_ne
    let U : Submodule K W := K ∙ v
    let Uperp : Submodule K W := B'.orthogonal U
    have hT_inv : ∀ w ∈ Uperp, T' w ∈ Uperp := by
      intro w hw u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      have hadj : B' (c • v) (T' w) = B' (T' (c • v)) w := (hT' (c • v) w).symm
      rw [hadj, map_smul, hv_eig, smul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hw v (Submodule.mem_span_singleton_self v), mul_zero]
    let B_perp : BilinForm K Uperp := B'.restrict Uperp
    have hB_perp : B_perp.IsPosDef :=
      ⟨⟨fun x y ↦ hB'.isSymm.eq x y⟩,
        fun x hx ↦ hB'.pos_of_ne_zero (Submodule.coe_eq_zero.not.mpr hx)⟩
    let T_perp : Module.End K Uperp := T'.restrict hT_inv
    have hT_perp : IsAdjointPair B_perp B_perp T_perp T_perp := fun x y ↦ hT' x y
    have hfin_U : Module.finrank K U = 1 := finrank_span_singleton hv_ne
    have hfin_perp : Module.finrank K Uperp = n := by
      have horth := B'.finrank_orthogonal hB'.nondegenerate U
      rw [hn, hfin_U, Nat.add_sub_cancel] at horth
      exact horth
    -- Step 2: Apply the induction hypothesis on `Uperp` and adjoin `v`.
    obtain ⟨μ_perp, b_perp, hb_bilin, hb_eig⟩ :=
      exists_orthonormal_eigenbasis_aux n hB_perp hT_perp hfin_perp
    let μ : Fin (n + 1) → K := Fin.cons μ₀ μ_perp
    let e : Fin (n + 1) → W := Fin.cons v (fun i ↦ (b_perp i : W))
    have he_bilin : ∀ i j : Fin (n + 1), B' (e i) (e j) = if i = j then 1 else 0 := by
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [e, hv_unit]
      · simp only [e, Fin.cons_zero, Fin.cons_succ]
        rw [ite_eq_right (Fin.succ_ne_zero j').symm]
        exact (b_perp j').2 v (Submodule.mem_span_singleton_self v)
      · simp only [e, Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
        rw [show B' (b_perp i' : W) v = B' v (b_perp i' : W) from hB'.isSymm.eq _ _]
        exact (b_perp i').2 v (Submodule.mem_span_singleton_self v)
      · simp only [e, Fin.cons_succ, Fin.succ_inj]
        exact hb_bilin i' j'
    -- Step 3: Upgrade the orthonormal family `e` to a `K`-basis of `W`.
    have he_ortho : B'.iIsOrtho e := fun i j hij ↦ by
      change B' (e i) (e j) = 0
      rw [he_bilin i j, ite_eq_right hij]
    have he_li : LinearIndependent K e :=
      B'.linearIndependent_of_iIsOrtho he_ortho fun i ↦ by simp [he_bilin i i]
    let b : Module.Basis (Fin (n + 1)) K W :=
      basisOfLinearIndependentOfCardEqFinrank' e he_li (by simp [hn])
    have hbi : ∀ k, b k = e k := fun k ↦
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' e he_li (by simp [hn])) k
    refine ⟨μ, b, fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [hbi i, hbi j, he_bilin i j]
    · rw [hbi i]
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact hv_eig
      · exact congr_arg Subtype.val (hb_eig i')

private lemma exists_sorted_eigenbasis_aux (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) :
    ∃ (μ : Fin (Module.finrank K V) → K) (b : Module.Basis (Fin (Module.finrank K V)) K V),
      Monotone μ ∧
      (∀ i j, B (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i, T (b i) = μ i • b i) := by
  obtain ⟨μ₀, b₀, hb₀, hT₀⟩ := exists_orthonormal_eigenbasis_aux (Module.finrank K V) hB hT rfl
  let σ := Tuple.sort μ₀
  refine ⟨μ₀ ∘ σ, b₀.reindex σ.symm, Tuple.monotone_sort μ₀, fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp [hb₀]
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm, Function.comp_apply, hT₀]

/-- The eigenvalues `Fin (Module.finrank K V) → K` of a `B`-self-adjoint endomorphism
`T : Module.End K V` with respect to a positive definite symmetric bilinear form `B` over a real
closed field `K`, sorted in nondecreasing order. -/
noncomputable def IsPosDef.eigenvalues (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) : Fin (Module.finrank K V) → K :=
  (exists_sorted_eigenbasis_aux hB hT).choose

/-- A `B`-orthonormal `K`-basis of eigenvectors of a `B`-self-adjoint endomorphism
`T : Module.End K V` over a real closed field `K`, ordered to match `hB.eigenvalues hT`. -/
noncomputable def IsPosDef.eigenbasis (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) : Module.Basis (Fin (Module.finrank K V)) K V :=
  (exists_sorted_eigenbasis_aux hB hT).choose_spec.choose

/-- The eigenvalue tuple `hB.eigenvalues hT` is nondecreasing (`Monotone`). -/
theorem IsPosDef.monotone_eigenvalues (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) : Monotone (hB.eigenvalues hT) :=
  (exists_sorted_eigenbasis_aux hB hT).choose_spec.choose_spec.1

/-- `B`-orthonormality of `hB.eigenbasis hT`:
`B (hB.eigenbasis hT i) (hB.eigenbasis hT j) = if i = j then 1 else 0`. -/
theorem IsPosDef.eigenbasis_apply_bilin (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (i j : Fin (Module.finrank K V)) :
    B (hB.eigenbasis hT i) (hB.eigenbasis hT j) = if i = j then 1 else 0 :=
  (exists_sorted_eigenbasis_aux hB hT).choose_spec.choose_spec.2.1 i j

/-- Every vector in `hB.eigenbasis hT` has `B`-norm equal to `1`. -/
@[grind =]
theorem IsPosDef.bilinNorm_eigenbasis (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (i : Fin (Module.finrank K V)) :
    hB.isPosSemidef.bilinNorm (hB.eigenbasis hT i) = 1 :=
  (sq_eq_sq₀ (hB.isPosSemidef.bilinNorm_nonneg _) zero_le_one).mp
    (by simp [hB.eigenbasis_apply_bilin hT i i])

/-- Eigenvector equation `T (hB.eigenbasis hT i) = hB.eigenvalues hT i • hB.eigenbasis hT i`. -/
@[grind =]
theorem IsPosDef.apply_eigenbasis (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (i : Fin (Module.finrank K V)) :
    T (hB.eigenbasis hT i) = hB.eigenvalues hT i • hB.eigenbasis hT i :=
  (exists_sorted_eigenbasis_aux hB hT).choose_spec.choose_spec.2.2 i

/-- Coordinate formula `(hB.eigenbasis hT).repr u i = B u (hB.eigenbasis hT i)`. -/
@[grind =]
theorem IsPosDef.repr_eigenbasis_apply (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (u : V) (i : Fin (Module.finrank K V)) :
    (hB.eigenbasis hT).repr u i = B u (hB.eigenbasis hT i) := by
  conv_rhs => rw [← (hB.eigenbasis hT).sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    hB.eigenbasis_apply_bilin hT, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Orthonormal Fourier expansion `u = ∑ i, B u (hB.eigenbasis hT i) • hB.eigenbasis hT i`. -/
theorem IsPosDef.eq_sum_bilin_smul_eigenbasis (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (u : V) :
    u = ∑ i, B u (hB.eigenbasis hT i) • hB.eigenbasis hT i := by
  conv_lhs => rw [← (hB.eigenbasis hT).sum_repr u]
  simp_rw [hB.repr_eigenbasis_apply hT]

/-- Parseval identity `B u w = ∑ i, B u (hB.eigenbasis hT i) * B w (hB.eigenbasis hT i)`. -/
theorem IsPosDef.bilin_eq_sum_mul (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (u w : V) :
    B u w = ∑ i, B u (hB.eigenbasis hT i) * B w (hB.eigenbasis hT i) := by
  conv_lhs => rw [hB.eq_sum_bilin_smul_eigenbasis hT u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show B (hB.eigenbasis hT i) w = B w (hB.eigenbasis hT i) from hB.isSymm.eq _ _]

/-- Quadratic Parseval identity `B u u = ∑ i, B u (hB.eigenbasis hT i) ^ 2`. -/
theorem IsPosDef.bilin_self_eq_sum_sq (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (u : V) :
    B u u = ∑ i, B u (hB.eigenbasis hT i) ^ 2 := by
  simp_rw [hB.bilin_eq_sum_mul hT u u, sq]

/-- Spectral expansion of the operator quadratic/bilinear form:
`B (T u) w = ∑ i, hB.eigenvalues hT i * B u (hB.eigenbasis hT i) * B w (hB.eigenbasis hT i)`. -/
theorem IsPosDef.bilin_apply_operator_eq_sum (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (u w : V) :
    B (T u) w =
      ∑ i, hB.eigenvalues hT i * B u (hB.eigenbasis hT i) * B w (hB.eigenbasis hT i) := by
  conv_lhs => rw [hB.eq_sum_bilin_smul_eigenbasis hT u]
  simp only [map_sum, map_smul, hB.apply_eigenbasis hT, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show B (hB.eigenbasis hT i) w = B w (hB.eigenbasis hT i) from hB.isSymm.eq _ _]
  ring

private lemma toMatrix_eigenbasis (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) :
    LinearMap.toMatrix (hB.eigenbasis hT) (hB.eigenbasis hT) T =
      Matrix.diagonal (hB.eigenvalues hT) := by
  ext i j
  simp only [LinearMap.toMatrix_apply, hB.apply_eigenbasis hT, map_smul, Finsupp.coe_smul,
    Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Linear factorization of the characteristic polynomial into sorted eigenvalues:
`T.charpoly = ∏ i, (X - C (hB.eigenvalues hT i))`. -/
theorem IsPosDef.charpoly_eq_prod_eigenvalues (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) :
    T.charpoly = ∏ i, (X - C (hB.eigenvalues hT i)) := by
  rw [← LinearMap.charpoly_toMatrix T (hB.eigenbasis hT), toMatrix_eigenbasis hB hT,
    Matrix.charpoly_diagonal]

/-- The trace of `T` equals the sum of its sorted eigenvalues `∑ i, hB.eigenvalues hT i`. -/
theorem IsPosDef.trace_eq_sum_eigenvalues (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) :
    LinearMap.trace K V T = ∑ i, hB.eigenvalues hT i := by
  rw [LinearMap.trace_eq_matrix_trace K (hB.eigenbasis hT) T, toMatrix_eigenbasis hB hT,
    Matrix.trace_diagonal]

/-- A scalar `μ : K` is a root of `T.charpoly` if and only if `μ` appears in `hB.eigenvalues hT`. -/
theorem IsPosDef.isRoot_charpoly_iff_exists_eigenvalues (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) {μ : K} :
    T.charpoly.IsRoot μ ↔ ∃ i, hB.eigenvalues hT i = μ := by
  rw [hB.charpoly_eq_prod_eigenvalues hT, Polynomial.IsRoot.def, Polynomial.eval_prod]
  simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    sub_eq_zero]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- Every entry `hB.eigenvalues hT i` is an eigenvalue of `T` (`Module.End.HasEigenvalue`). -/
theorem IsPosDef.hasEigenvalue_eigenvalues (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (i : Fin (Module.finrank K V)) :
    Module.End.HasEigenvalue T (hB.eigenvalues hT i) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (hB.apply_eigenbasis hT i), (hB.eigenbasis hT).ne_zero i⟩

/-- A scalar `μ : K` is an eigenvalue of `T` if and only if `μ = hB.eigenvalues hT i` for some
`i : Fin (Module.finrank K V)`. -/
theorem IsPosDef.hasEigenvalue_iff_exists_eigenvalues (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) {μ : K} :
    Module.End.HasEigenvalue T μ ↔ ∃ i, hB.eigenvalues hT i = μ :=
  (Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).trans
    (hB.isRoot_charpoly_iff_exists_eigenvalues hT)

/-- **Geometric multiplicity equals index count**: `Module.finrank K (Module.End.eigenspace T μ)`
equals the number of indices `i` with `hB.eigenvalues hT i = μ`. -/
theorem IsPosDef.finrank_eigenspace_eq_count (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (μ : K) :
    Module.finrank K (Module.End.eigenspace T μ) =
      Fintype.card {i // hB.eigenvalues hT i = μ} := by
  -- Step 1: Characterize `eigenspace T μ` by vanishing coordinates off `{i | eigenvalues i = μ}`.
  let b := hB.eigenbasis hT
  have hb_eq : b = hB.eigenbasis hT := rfl
  have hmem : ∀ u : V, u ∈ Module.End.eigenspace T μ ↔
      ∀ i, hB.eigenvalues hT i ≠ μ → b.repr u i = 0 := by
    intro u
    rw [Module.End.mem_eigenspace_iff]
    refine ⟨fun hu i hne ↦ ?_, fun hcoord ↦ ?_⟩
    · have h1 : B (T u) (b i) = B (μ • u) (b i) := by rw [hu]
      rw [hT u (b i), hb_eq, hB.apply_eigenbasis hT i] at h1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
      have hsub : (hB.eigenvalues hT i - μ) * B u (b i) = 0 := by linear_combination h1
      rw [hb_eq, hB.repr_eigenbasis_apply hT]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    · apply b.repr.injective
      ext i
      have hTu : b.repr (T u) i = hB.eigenvalues hT i * b.repr u i := by
        simp only [hb_eq, hB.repr_eigenbasis_apply hT, hT u (hB.eigenbasis hT i),
          hB.apply_eigenbasis hT i, map_smul, smul_eq_mul]
      rw [hTu, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hi : hB.eigenvalues hT i = μ
      · rw [hi]
      · rw [hcoord i hi, mul_zero, mul_zero]
  -- Step 2: Construct a linear equivalence `eigenspace T μ ≃ₗ[K] ({i // eigenvalues i = μ} → K)`.
  let e : Module.End.eigenspace T μ ≃ₗ[K] ({i // hB.eigenvalues hT i = μ} → K) :=
    { toFun := fun u j ↦ b.repr u.1 j.1
      map_add' := fun u w ↦ by ext j; simp
      map_smul' := fun c u ↦ by ext j; simp
      invFun := fun f ↦ ⟨∑ j : {i // hB.eigenvalues hT i = μ}, f j • b j.1, by
        rw [hmem]
        intro i hi
        rw [← b.coord_apply, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [b.coord_apply, map_smul, Finsupp.smul_apply, b.repr_self, smul_eq_mul,
          Finsupp.single_eq_of_ne (by rintro rfl; exact hi j.2), mul_zero]⟩
      left_inv := fun u ↦ by
        ext1
        dsimp only
        have hsum : ∑ j : {i // hB.eigenvalues hT i = μ}, b.repr u.1 j.1 • b j.1 =
            ∑ i : Fin (Module.finrank K V), b.repr u.1 i • b i := by
          let s : Finset (Fin (Module.finrank K V)) :=
            Finset.univ.filter fun i ↦ hB.eigenvalues hT i = μ
          have hs_eq : (∑ j : {i // hB.eigenvalues hT i = μ}, b.repr u.1 j.1 • b j.1) =
              ∑ i ∈ s, b.repr u.1 i • b i :=
            (Finset.sum_subtype s (fun i ↦ by simp [s]) (fun i ↦ b.repr u.1 i • b i)).symm
          rw [hs_eq]
          refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦ ?_
          have hne : hB.eigenvalues hT i ≠ μ := by simpa [s] using hi
          rw [(hmem u.1).mp u.2 i hne, zero_smul]
        rw [hsum, b.sum_repr]
      right_inv := fun f ↦ by
        ext k
        dsimp only
        rw [← b.coord_apply, map_sum, Finset.sum_eq_single k]
        · simp [b.coord_apply, b.repr_self]
        · intro j _ hjk
          rw [b.coord_apply, map_smul, Finsupp.smul_apply, b.repr_self, smul_eq_mul,
            Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hjk.symm), mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- **Geometric multiplicity equals algebraic multiplicity**:
`Module.finrank K (Module.End.eigenspace T μ) = Polynomial.rootMultiplicity μ T.charpoly`. -/
theorem IsPosDef.finrank_eigenspace_eq_rootMultiplicity (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (μ : K) :
    Module.finrank K (Module.End.eigenspace T μ) =
      Polynomial.rootMultiplicity μ T.charpoly := by
  rw [hB.finrank_eigenspace_eq_count hT μ, ← Polynomial.count_roots,
    hB.charpoly_eq_prod_eigenvalues hT]
  change Fintype.card {i // hB.eigenvalues hT i = μ} =
    (Multiset.prod (Multiset.map (fun i ↦ X - C (hB.eigenvalues hT i)) Finset.univ.val)).roots.count
      μ
  have hmap : Multiset.map (fun i ↦ X - C (hB.eigenvalues hT i)) Finset.univ.val =
      Multiset.map (fun x : K ↦ X - C x)
        (Multiset.map (hB.eigenvalues hT) Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C, Multiset.count_map, ← Finset.filter_val,
    ← Finset.card_def, Fintype.card_subtype]
  congr 1
  ext i
  simp [eq_comm]

end SpectralDecomposition

/-! ### Part 4: Rayleigh Quotient and Orthogonal-Complement Variational Bounds -/

section RayleighQuotient

section RayleighBasic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The **Rayleigh quotient** `B (T u) u / B u u` of an endomorphism `T : Module.End K V` with
respect to a bilinear form `B : BilinForm K V` at `u : V` (equal to `0` at `u = 0` under totalized
division). -/
@[expose] noncomputable def rayleighQuotient (B : BilinForm K V) (T : Module.End K V) (u : V) : K :=
  B (T u) u / B u u

/-- Definitional unfolding of `LinearMap.rayleighQuotient`. -/
theorem rayleighQuotient_def (B : BilinForm K V) (T : Module.End K V) (u : V) :
    B.rayleighQuotient T u = B (T u) u / B u u :=
  rfl

@[grind =]
theorem rayleighQuotient_apply (B : BilinForm K V) (T : Module.End K V) (u : V) :
    B.rayleighQuotient T u = B (T u) u / B u u :=
  rfl

@[simp, grind =]
theorem rayleighQuotient_zero (B : BilinForm K V) (T : Module.End K V) :
    B.rayleighQuotient T 0 = 0 := by
  simp [rayleighQuotient_def]

@[simp, grind =]
theorem rayleighQuotient_neg (B : BilinForm K V) (T : Module.End K V) (u : V) :
    B.rayleighQuotient T (-u) = B.rayleighQuotient T u := by
  simp [rayleighQuotient_def]

/-- Scale invariance of `LinearMap.rayleighQuotient` under nonzero scalars `c ≠ 0`. -/
theorem rayleighQuotient_smul (B : BilinForm K V) (T : Module.End K V) {c : K} (hc : c ≠ 0)
    (u : V) : B.rayleighQuotient T (c • u) = B.rayleighQuotient T u := by
  simp only [rayleighQuotient_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
  calc c * (c * B (T u) u) / (c * (c * B u u))
      = (c * c) * B (T u) u / ((c * c) * B u u) := by ring
    _ = B (T u) u / B u u := mul_div_mul_left _ _ (mul_ne_zero hc hc)

end RayleighBasic

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {B : BilinForm K V}

/-- At each basis vector of `hB.eigenbasis hT`, the Rayleigh quotient equals the corresponding
eigenvalue `hB.eigenvalues hT i`. -/
@[grind =]
theorem IsPosDef.rayleighQuotient_eigenbasis (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (i : Fin (Module.finrank K V)) :
    B.rayleighQuotient T (hB.eigenbasis hT i) = hB.eigenvalues hT i := by
  simp [rayleighQuotient_def, hB.apply_eigenbasis hT i, hB.eigenbasis_apply_bilin hT i i]

/-- **Lower variational bound on the upper spectral complement**: if `u ≠ 0` is `B`-orthogonal to
`hB.eigenbasis hT i` for all `i < k`, then `hB.eigenvalues hT k ≤ B.rayleighQuotient T u`. -/
theorem IsPosDef.eigenvalues_le_rayleighQuotient_of_orthogonal_lt (hB : B.IsPosDef)
    {T : Module.End K V} (hT : IsAdjointPair B B T T) (k : Fin (Module.finrank K V)) {u : V}
    (hu : u ≠ 0) (horth : ∀ i, i < k → B u (hB.eigenbasis hT i) = 0) :
    hB.eigenvalues hT k ≤ B.rayleighQuotient T u := by
  rw [rayleighQuotient_def, le_div_iff₀ (hB.pos_of_ne_zero hu), hB.bilin_self_eq_sum_sq hT u,
    hB.bilin_apply_operator_eq_sum hT u u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hik : i < k
  · simp [horth i hik]
  · rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (hB.monotone_eigenvalues hT (not_lt.mp hik)) (sq_nonneg _)

/-- **Upper variational bound on the lower spectral complement**: if `u ≠ 0` is `B`-orthogonal to
`hB.eigenbasis hT i` for all `k < i`, then `B.rayleighQuotient T u ≤ hB.eigenvalues hT k`. -/
theorem IsPosDef.rayleighQuotient_le_eigenvalues_of_orthogonal_gt (hB : B.IsPosDef)
    {T : Module.End K V} (hT : IsAdjointPair B B T T) (k : Fin (Module.finrank K V)) {u : V}
    (hu : u ≠ 0) (horth : ∀ i, k < i → B u (hB.eigenbasis hT i) = 0) :
    B.rayleighQuotient T u ≤ hB.eigenvalues hT k := by
  rw [rayleighQuotient_def, div_le_iff₀ (hB.pos_of_ne_zero hu), hB.bilin_self_eq_sum_sq hT u,
    hB.bilin_apply_operator_eq_sum hT u u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hki : k < i
  · simp [horth i hki]
  · rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (hB.monotone_eigenvalues hT (not_lt.mp hki)) (sq_nonneg _)

/-- **Extremal characterization (`IsLeast`) of the `k`-th eigenvalue**: `hB.eigenvalues hT k` is the
least Rayleigh quotient among nonzero vectors `B`-orthogonal to `hB.eigenbasis hT i` for all
`i < k`, attained at `u = hB.eigenbasis hT k`. -/
theorem IsPosDef.isLeast_rayleighQuotient_orthogonal_lt (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (k : Fin (Module.finrank K V)) :
    IsLeast {r : K | ∃ u : V, u ≠ 0 ∧ (∀ i, i < k → B u (hB.eigenbasis hT i) = 0) ∧
      B.rayleighQuotient T u = r} (hB.eigenvalues hT k) := by
  refine ⟨⟨hB.eigenbasis hT k, (hB.eigenbasis hT).ne_zero k, fun i hik ↦ ?_,
      hB.rayleighQuotient_eigenbasis hT k⟩, ?_⟩
  · simp [hB.eigenbasis_apply_bilin hT k i, ne_of_gt hik]
  · rintro _ ⟨u, hu, horth, rfl⟩
    exact hB.eigenvalues_le_rayleighQuotient_of_orthogonal_lt hT k hu horth

/-- **Extremal characterization (`IsGreatest`) of the `k`-th eigenvalue**: `hB.eigenvalues hT k` is
the greatest Rayleigh quotient among nonzero vectors `B`-orthogonal to `hB.eigenbasis hT i` for all
`k < i`, attained at `u = hB.eigenbasis hT k`. -/
theorem IsPosDef.isGreatest_rayleighQuotient_orthogonal_gt (hB : B.IsPosDef) {T : Module.End K V}
    (hT : IsAdjointPair B B T T) (k : Fin (Module.finrank K V)) :
    IsGreatest {r : K | ∃ u : V, u ≠ 0 ∧ (∀ i, k < i → B u (hB.eigenbasis hT i) = 0) ∧
      B.rayleighQuotient T u = r} (hB.eigenvalues hT k) := by
  refine ⟨⟨hB.eigenbasis hT k, (hB.eigenbasis hT).ne_zero k, fun i hki ↦ ?_,
      hB.rayleighQuotient_eigenbasis hT k⟩, ?_⟩
  · simp [hB.eigenbasis_apply_bilin hT k i, ne_of_lt hki]
  · rintro _ ⟨u, hu, horth, rfl⟩
    exact hB.rayleighQuotient_le_eigenvalues_of_orthogonal_gt hT k hu horth

end RayleighQuotient

/-! ### Part 5: Concrete Weighted Witness and Sharpness Counterexamples -/

section Witnesses

/-- Over any strictly linearly ordered commutative ring `R`, `BilinForm.dotBilinFinTwo R` is
positive definite. -/
theorem BilinForm.isPosDef_dotBilinFinTwo (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] : (BilinForm.dotBilinFinTwo R).IsPosDef := by
  refine ⟨⟨(BilinForm.isSymm_dotBilinFinTwo R).eq⟩, fun x hx ↦ ?_⟩
  simp only [BilinForm.dotBilinFinTwo_apply, ← sq]
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))) fun h0 ↦ hx ?_
  obtain ⟨h00, h01⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))).mp h0.symm
  ext i; fin_cases i
  · exact sq_eq_zero_iff.mp h00
  · exact sq_eq_zero_iff.mp h01

/-- Weighted symmetric bilinear form `(x, y) ↦ x 0 * y 0 + 2 * x 1 * y 1` on `Fin 2 → K`. -/
@[expose] def weightedRCFBilinFinTwo (K : Type*) [CommRing K] : BilinForm K (Fin 2 → K) :=
  LinearMap.mk₂ K (fun x y ↦ x 0 * y 0 + 2 * x 1 * y 1)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp, grind =]
theorem weightedRCFBilinFinTwo_apply {K : Type*} [CommRing K] (x y : Fin 2 → K) :
    weightedRCFBilinFinTwo K x y = x 0 * y 0 + 2 * x 1 * y 1 :=
  rfl

/-- Over any strictly linearly ordered commutative ring `K`, `weightedRCFBilinFinTwo K` is positive
definite. -/
theorem isPosDef_weightedRCFBilinFinTwo (K : Type*) [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] : (weightedRCFBilinFinTwo K).IsPosDef := by
  refine ⟨⟨fun x y ↦ by simp only [weightedRCFBilinFinTwo_apply, RingHom.id_apply]; ring⟩,
    fun x hx ↦ ?_⟩
  have hsq : weightedRCFBilinFinTwo K x x = x 0 ^ 2 + 2 * x 1 ^ 2 := by
    simp only [weightedRCFBilinFinTwo_apply]; ring
  rw [hsq]
  have hnn1 : 0 ≤ 2 * x 1 ^ 2 := mul_nonneg zero_le_two (sq_nonneg (x 1))
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg (x 0)) hnn1) fun h0 ↦ hx ?_
  obtain ⟨h00, h01⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (x 0)) hnn1).mp h0.symm
  ext i; fin_cases i
  · exact sq_eq_zero_iff.mp h00
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h01).resolve_left two_ne_zero)

/-- Endomorphism `(x 0, x 1) ↦ (x 0 + 2 * x 1, x 0 + x 1)` on `Fin 2 → K`, whose matrix in the
standard basis is non-symmetric yet `weightedRCFBilinFinTwo K`-self-adjoint. -/
@[expose] def weightedRCFSymmEndFinTwo (K : Type*) [CommRing K] : Module.End K (Fin 2 → K) :=
  Matrix.toLin' (Matrix.of ![![(1 : K), 2], ![1, 1]])

/-- `weightedRCFSymmEndFinTwo K` is self-adjoint with respect to `weightedRCFBilinFinTwo K`. -/
theorem isAdjointPair_weightedRCFSymmEndFinTwo (K : Type*) [CommRing K] :
    IsAdjointPair (weightedRCFBilinFinTwo K) (weightedRCFBilinFinTwo K)
      (weightedRCFSymmEndFinTwo K) (weightedRCFSymmEndFinTwo K) := by
  intro x y
  simp only [weightedRCFBilinFinTwo_apply, weightedRCFSymmEndFinTwo, Matrix.toLin'_apply,
    Matrix.mulVec, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    dotProduct, Fin.sum_univ_two]
  ring

/-- The characteristic polynomial of `weightedRCFSymmEndFinTwo K` is `X ^ 2 - 2 * X - 1`. -/
theorem charpoly_weightedRCFSymmEndFinTwo (K : Type*) [Field K] :
    (weightedRCFSymmEndFinTwo K).charpoly = X ^ 2 - 2 * X - 1 := by
  rw [weightedRCFSymmEndFinTwo, Matrix.charpoly_toLin', Matrix.charpoly_fin_two,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub,
    map_mul, map_one, map_ofNat]
  ring

/-- Over any real closed field `K`, the sorted eigenvalues of `weightedRCFSymmEndFinTwo K` with
respect to `weightedRCFBilinFinTwo K` are `1 - √2 < 1 + √2`. -/
theorem eigenvalues_weightedRCFSymmEndFinTwo (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] :
    let hB := isPosDef_weightedRCFBilinFinTwo K
    let hT := isAdjointPair_weightedRCFSymmEndFinTwo K
    let s := TauCeti.RealClosure.nonnegSqrt (zero_le_two : (0 : K) ≤ 2)
    hB.eigenvalues hT ⟨0, by simp⟩ = 1 - s ∧
      hB.eigenvalues hT ⟨1, by simp⟩ = 1 + s ∧ 1 - s < 1 + s := by
  intro hB hT s
  -- Step 1: Verify `1 - s < 1 + s` are both roots of the characteristic polynomial.
  have hs_sq : s ^ 2 = 2 := TauCeti.RealClosure.sq_nonnegSqrt zero_le_two
  have hs_pos : 0 < s := lt_of_le_of_ne (TauCeti.RealClosure.nonnegSqrt_nonneg zero_le_two)
    fun h0 ↦ by norm_num [← h0] at hs_sq
  have hlt : 1 - s < 1 + s := by linarith
  have hroot_sub : (weightedRCFSymmEndFinTwo K).charpoly.IsRoot (1 - s) := by
    rw [charpoly_weightedRCFSymmEndFinTwo, Polynomial.IsRoot.def]
    simp only [eval_sub, eval_pow, eval_mul, eval_ofNat, eval_X, eval_one]
    linear_combination hs_sq
  have hroot_add : (weightedRCFSymmEndFinTwo K).charpoly.IsRoot (1 + s) := by
    rw [charpoly_weightedRCFSymmEndFinTwo, Polynomial.IsRoot.def]
    simp only [eval_sub, eval_pow, eval_mul, eval_ofNat, eval_X, eval_one]
    linear_combination hs_sq
  -- Step 2: Pin the sorted indices of `1 - s` and `1 + s` by monotonicity on `Fin 2`.
  obtain ⟨i₀, hi₀⟩ := (hB.isRoot_charpoly_iff_exists_eigenvalues hT).mp hroot_sub
  obtain ⟨i₁, hi₁⟩ := (hB.isRoot_charpoly_iff_exists_eigenvalues hT).mp hroot_add
  have hfin : Module.finrank K (Fin 2 → K) = 2 := Module.finrank_fin_fun K
  let idx0 : Fin (Module.finrank K (Fin 2 → K)) := ⟨0, by omega⟩
  let idx1 : Fin (Module.finrank K (Fin 2 → K)) := ⟨1, by omega⟩
  have hcases : ∀ j : Fin (Module.finrank K (Fin 2 → K)), j = idx0 ∨ j = idx1 := by
    intro ⟨j, hj⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hi₀_eq : i₀ = idx0 := by
    rcases hcases i₀ with h | h
    · exact h
    · exfalso
      have hi1_lt : i₁.1 < 2 := lt_of_lt_of_eq i₁.isLt hfin
      have hle : hB.eigenvalues hT i₁ ≤ hB.eigenvalues hT i₀ := by
        refine hB.monotone_eigenvalues hT ?_
        rw [h, Fin.le_def]
        exact Nat.le_of_lt_succ hi1_lt
      linarith [hi₀, hi₁]
  have hi₁_eq : i₁ = idx1 := by
    rcases hcases i₁ with h | h
    · exfalso
      have hle : hB.eigenvalues hT i₁ ≤ hB.eigenvalues hT i₀ := by
        refine hB.monotone_eigenvalues hT ?_
        rw [h, Fin.le_def]
        exact Nat.zero_le _
      linarith [hi₀, hi₁]
    · exact h
  have h0_val : hB.eigenvalues hT ⟨0, by simp⟩ = 1 - s := by
    rwa [hi₀_eq] at hi₀
  have h1_val : hB.eigenvalues hT ⟨1, by simp⟩ = 1 + s := by
    rwa [hi₁_eq] at hi₁
  exact ⟨h0_val, h1_val, hlt⟩

private lemma rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have hnum_den : (q.num.natAbs : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have h1 : (q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2 = 2 := by
      rw [← div_pow, Rat.num_div_den, hq]
    have hden_ne : ((q.den : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.den_nz)
    have h2 : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := (div_eq_iff hden_ne).mp h1
    have habs : ((q.num.natAbs : ℤ) : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
      exact_mod_cast Int.natAbs_sq q.num
    simpa using habs.trans h2
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by exact_mod_cast hnum_den
  have hdvd_num : 2 ∣ q.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 2, hnat⟩
  obtain ⟨k, hk⟩ := hdvd_num
  have hden_sq : q.den ^ 2 = 2 * k ^ 2 := by
    rw [hk, mul_pow] at hnat
    linarith
  have hdvd_den : 2 ∣ q.den :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hden_sq⟩
  exact Nat.not_coprime_of_dvd_of_dvd one_lt_two ⟨k, hk⟩ hdvd_den q.reduced

/-- The ordered field `ℚ` is not real closed (`2 > 0` has no rational square root). -/
theorem not_isRealClosed_rat : ¬ IsRealClosed ℚ := by
  intro _
  obtain ⟨q, hq⟩ := IsSquare.of_nonneg (show (0 : ℚ) ≤ 2 by norm_num)
  exact rat_sq_ne_two q (by rw [sq, ← hq])

/-- Symmetric reflection matrix `![![1, 1], ![1, -1]]` over `ℚ`. -/
@[expose] def ratReflectionMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![1, 1], ![1, -1]]

/-- `Matrix.toLin' ratReflectionMatrix` is self-adjoint for `BilinForm.dotBilinFinTwo ℚ`. -/
theorem isAdjointPair_ratReflectionMatrix :
    IsAdjointPair (BilinForm.dotBilinFinTwo ℚ) (BilinForm.dotBilinFinTwo ℚ)
      (Matrix.toLin' ratReflectionMatrix) (Matrix.toLin' ratReflectionMatrix) := by
  intro x y
  simp only [BilinForm.dotBilinFinTwo_apply, ratReflectionMatrix, Matrix.toLin'_apply,
    Matrix.mulVec, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    dotProduct, Fin.sum_univ_two]
  ring

/-- The characteristic polynomial of `Matrix.toLin' ratReflectionMatrix` is `X ^ 2 - 2`. -/
theorem charpoly_ratReflectionMatrix :
    (Matrix.toLin' ratReflectionMatrix).charpoly = X ^ 2 - 2 := by
  rw [Matrix.charpoly_toLin', Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [ratReflectionMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_add, map_sub, map_mul, map_neg, map_one]
  ring

/-- **Sharpness of `[IsRealClosed K]`**: over `ℚ`, `Matrix.toLin' ratReflectionMatrix` is
self-adjoint with respect to the positive definite form `BilinForm.dotBilinFinTwo ℚ`, yet has no
eigenvalue in `ℚ`. -/
theorem not_hasEigenvalue_ratReflectionMatrix (μ : ℚ) :
    ¬ Module.End.HasEigenvalue (Matrix.toLin' ratReflectionMatrix) μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_ratReflectionMatrix,
    Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_ofNat, sub_eq_zero]
  exact rat_sq_ne_two μ

/-- Skew-symmetric `90°` rotation matrix `![![0, -1], ![1, 0]]` over `ℝ`. -/
@[expose] def realRotationMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- `Matrix.toLin' realRotationMatrix` is not self-adjoint for `BilinForm.dotBilinFinTwo ℝ`. -/
theorem not_isAdjointPair_realRotationMatrix :
    ¬ IsAdjointPair (BilinForm.dotBilinFinTwo ℝ) (BilinForm.dotBilinFinTwo ℝ)
      (Matrix.toLin' realRotationMatrix) (Matrix.toLin' realRotationMatrix) := by
  intro hadj
  have h := hadj ![1, 0] ![0, 1]
  simp only [BilinForm.dotBilinFinTwo_apply, realRotationMatrix, Matrix.toLin'_apply,
    Matrix.mulVec, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    dotProduct, Fin.sum_univ_two] at h
  norm_num at h

/-- The characteristic polynomial of `Matrix.toLin' realRotationMatrix` is `X ^ 2 + 1`. -/
theorem charpoly_realRotationMatrix :
    (Matrix.toLin' realRotationMatrix).charpoly = X ^ 2 + 1 := by
  rw [Matrix.charpoly_toLin', Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [realRotationMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_add, map_sub, map_mul, map_neg, map_zero, map_one]
  ring

/-- **Sharpness of `IsAdjointPair B B T T`**: over the real closed field `ℝ` with positive definite
form `BilinForm.dotBilinFinTwo ℝ`, the non-self-adjoint rotation `Matrix.toLin' realRotationMatrix`
has no real eigenvalue. -/
theorem not_hasEigenvalue_realRotationMatrix (μ : ℝ) :
    ¬ Module.End.HasEigenvalue (Matrix.toLin' realRotationMatrix) μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_realRotationMatrix,
    Polynomial.IsRoot.def, eval_add, eval_pow, eval_X, eval_one]
  nlinarith [sq_nonneg μ]

end Witnesses

end LinearMap
