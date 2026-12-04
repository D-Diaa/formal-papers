module

public import PaperLib.LinearAlgebra.Trace.Intertwining
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.LinearAlgebra.Charpoly.Projective

import PaperLib.FieldTheory.Minpoly.Charpoly
import PaperLib.LinearAlgebra.End.Cyclic
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Pi

/-!
# Algebraic Rescaling, Resultant Spectral Mapping, Exact Sequences, and Minimal-Polynomial Radicals

This module develops coordinate-free algebraic transformation laws for the characteristic
polynomial of a linear endomorphism over commutative rings and fields:

1. **Scalar multiplication, affine shifts, and automorphism inversion**: homogeneous root scaling
   `(c • A).charpoly = A.charpoly.scaleRoots c` and `(c • f).charpoly = f.charpoly.scaleRoots c`,
   affine shifts `(f + μ • 1).charpoly = f.charpoly.comp (X - C μ)` and
   `(c • f + μ • 1).charpoly = (f.charpoly.scaleRoots c).comp (X - C μ)`, reversed characteristic
   polynomial rescaling `projectiveCharpolyRev (c • f) = (projectiveCharpolyRev f).comp (C c * X)`
   on finite projective modules, and inverse characteristic polynomials `LinearEquiv.charpoly_symm`
   and `LinearMap.charpoly_of_mul_eq_one`.
2. **Resultant spectral mapping and split eigenvalue formulas**: basis-free resultant expressions
   `LinearMap.det_aeval_eq_resultant` and `LinearMap.charpoly_aeval_eq_resultant` over arbitrary
   commutative rings (including the zero ring), invariance of `det (aeval f p)` and
   `(aeval f p).charpoly` under `f.charpoly = g.charpoly`, and split product and sum spectral
   mapping formulas for `(aeval f p).charpoly`, `det (aeval f p)`, and `trace K V (aeval f p)` over
   integral domains and algebraically closed fields.
3. **Indexed products, direct sums, short exact sequences, and intertwiners**: multiplicativity
   across finite products `LinearMap.charpoly_piMap` (via `Matrix.charpoly_blockDiagonal'` from
   `PaperLib.FieldTheory.Minpoly.Charpoly`), finite direct sums `DirectSum.charpoly_lmap`, short
   exact sequences of finite free modules `LinearMap.charpoly_eq_mul_of_exact` (with freeness
   transfer `Module.Free.of_exact`, `Module.Free.of_ker_range`, and
   `Module.Free.of_submodule_quotient`), and the intertwining kernel--cokernel identity
   `A.charpoly * hf.cokerEndo.charpoly = B.charpoly * hf.kerEndo.charpoly`.
4. **Minimal-polynomial power divisibility and shared irreducible factors**: over any field `K`,
   strong Krylov-subspace induction establishes `f.charpoly ∣ minpoly K f ^ finrank K V`, yielding
   equality of irreducible divisors `p ∣ f.charpoly ↔ p ∣ minpoly K f` and polynomial coprimality
   `IsCoprime q f.charpoly ↔ IsCoprime q (minpoly K f)`, complemented by a concrete separation
   witness on `Fin 3 → K` where `charpoly ≠ minpoly` while `charpoly ∣ minpoly ^ finrank`.

## Main declarations

* `Matrix.charpoly_smul`, `Matrix.charpolyRev_smul`, `LinearMap.charpoly_smul`,
  `LinearMap.charpoly_add_smul`, `LinearMap.charpoly_smul_add_smul`,
  `LinearMap.projectiveCharpolyRev_smul`: root scaling and affine shift formulas for characteristic
  and reversed characteristic polynomials.
* `LinearEquiv.charpoly_symm`, `LinearMap.isUnit_det_of_mul_eq_one`,
  `LinearMap.charpoly_of_mul_eq_one`: characteristic polynomial of the inverse of a linear
  equivalence or unit endomorphism.
* `LinearMap.det_aeval_eq_resultant`, `LinearMap.charpoly_aeval_eq_resultant`,
  `LinearMap.det_aeval_eq_of_charpoly_eq_of_finrank_eq`,
  `LinearMap.charpoly_aeval_eq_of_charpoly_eq_of_finrank_eq`,
  `LinearMap.det_aeval_eq_of_charpoly_eq`, `LinearMap.charpoly_aeval_eq_of_charpoly_eq`:
  basis-free resultant spectral mapping over arbitrary commutative rings.
* `LinearMap.charpoly_aeval_eq_prod_roots_charpoly_of_splits`,
  `LinearMap.splits_charpoly_aeval_of_splits`,
  `LinearMap.det_aeval_eq_prod_roots_charpoly_of_splits`,
  `LinearMap.trace_aeval_eq_sum_roots_charpoly_of_splits`,
  `LinearMap.charpoly_pow_eq_prod_roots_charpoly_of_splits`,
  `LinearMap.charpoly_aeval_eq_prod_roots_charpoly`,
  `LinearMap.det_aeval_eq_prod_roots_charpoly`,
  `LinearMap.trace_aeval_eq_sum_roots_charpoly`: split spectral mapping over integral domains and
  algebraically closed fields.
* `LinearMap.charpoly_piMap`, `DirectSum.charpoly_lmap`,
  `Module.Free.of_ker_range`, `Module.Finite.of_ker_range`, `LinearMap.charpoly_eq_mul_of_exact`:
  multiplicativity across
  products, direct sums, and short exact sequences.
* `LinearMap.IsIntertwining.charpoly_kerEndo_mul_rangeEndo`,
  `LinearMap.IsIntertwining.charpoly_rangeEndo_mul_cokerEndo`,
  `LinearMap.IsIntertwining.charpoly_mul_cokerEndo_eq`: subquotient factorizations and
  kernel--cokernel balance for intertwining linear maps.
* `LinearMap.charpoly_dvd_minpoly_pow`, `LinearMap.dvd_charpoly_iff_dvd_minpoly`,
  `LinearMap.isCoprime_charpoly_iff`, `LinearMap.isCoprime_charpoly_left_iff`,
  `LinearMap.isCoprime_charpoly_iff_of_one_le_finrank`, `LinearMap.finThreeNilpotent`,
  `LinearMap.charpoly_finThreeNilpotent`, `LinearMap.minpoly_finThreeNilpotent`,
  `LinearMap.exists_fin_three_charpoly_ne_minpoly`: minimal-polynomial power bound, shared
  irreducible factors, coprimality equivalence, and rank-3 separation witness.
-/

@[expose] public section

open Polynomial Matrix Module
open scoped DirectSum

/-! ### Scalar multiplication, affine shifts, and automorphism inversion -/

namespace Matrix

section Smul

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- For any scalar `c` in a commutative ring `R` and any `n × n` matrix `A`, the characteristic
polynomial of `c • A` is obtained from `A.charpoly` by homogeneous root scaling
`Polynomial.scaleRoots`. -/
theorem charpoly_smul (c : R) (A : Matrix n n R) :
    (c • A).charpoly = A.charpoly.scaleRoots c := by
  nontriviality R
  ext k
  rw [coeff_scaleRoots, A.charpoly_natDegree_eq_dim]
  by_cases hk : k ≤ Fintype.card n
  · obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ Fintype.card n ∧ k = Fintype.card n - j :=
      ⟨Fintype.card n - k, Nat.sub_le _ _, (Nat.sub_sub_self hk).symm⟩
    rw [charpoly_coeff_eq_sum_minors (c • A) j hj, charpoly_coeff_eq_sum_minors A j hj,
      Nat.sub_sub_self hj, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hcard : Fintype.card s = j := by
      rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
    change ((c • A).submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det = _
    rw [show (c • A).submatrix (Subtype.val : s → n) (Subtype.val : s → n) =
        c • A.submatrix (Subtype.val : s → n) (Subtype.val : s → n) from rfl,
      det_smul, hcard, mul_comm (c ^ j)]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [(c • A).charpoly_natDegree_eq_dim]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [A.charpoly_natDegree_eq_dim]; omega), zero_mul]

/-- For any scalar `c` in a commutative ring `R` and any `n × n` matrix `A`, the reversed
characteristic polynomial `det (1 - X • (c • A))` is obtained from `A.charpolyRev` by substituting
`C c * X` for `X`. -/
theorem charpolyRev_smul (c : R) (A : Matrix n n R) :
    (c • A).charpolyRev = A.charpolyRev.comp (C c * X) := by
  rw [charpolyRev, ← coe_compRingHom_apply, charpolyRev, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [RingHom.mapMatrix_apply, map_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, smul_eq_mul, coe_compRingHom_apply, sub_comp, one_comp, mul_comp,
      X_comp, C_comp, map_mul]
    ring
  · simp only [RingHom.mapMatrix_apply, map_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
      Matrix.smul_apply, smul_eq_mul, coe_compRingHom_apply, zero_sub, neg_comp, mul_comp,
      X_comp, C_comp, map_mul]
    ring

end Smul

end Matrix

namespace LinearMap

section SmulAndShift

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- On a finite free module over a commutative ring `R`, scaling an endomorphism `f` by `c : R`
scales the roots of its characteristic polynomial via `Polynomial.scaleRoots`. -/
theorem charpoly_smul [Module.Free R M] [Module.Finite R M] (c : R) (f : Module.End R M) :
    (c • f).charpoly = f.charpoly.scaleRoots c := by
  let b := Module.Free.chooseBasis R M
  rw [← charpoly_toMatrix (c • f) b, ← charpoly_toMatrix f b, map_smul, Matrix.charpoly_smul]

/-- Adding a scalar multiple `μ • 1` to an endomorphism `f` of a finite free `R`-module shifts its
characteristic polynomial by `X ↦ X - C μ`. -/
theorem charpoly_add_smul [Module.Free R M] [Module.Finite R M] (f : Module.End R M) (μ : R) :
    (f + μ • 1).charpoly = f.charpoly.comp (X - C μ) := by
  have hsub : f + μ • (1 : Module.End R M) = f - (-μ) • 1 := by
    rw [neg_smul, sub_neg_eq_add]
  rw [hsub, charpoly_sub_smul, map_neg, sub_eq_add_neg]

/-- For an affine combination `c • f + μ • 1` on a finite free `R`-module, the characteristic
polynomial is `(f.charpoly.scaleRoots c).comp (X - C μ)`. -/
theorem charpoly_smul_add_smul [Module.Free R M] [Module.Finite R M] (c μ : R)
    (f : Module.End R M) :
    (c • f + μ • 1).charpoly = (f.charpoly.scaleRoots c).comp (X - C μ) := by
  rw [charpoly_add_smul, charpoly_smul]

/-- On a finitely generated projective module over a commutative ring `R`, scaling an endomorphism
`f` by `c : R` substitutes `C c * X` into its reversed characteristic polynomial
`LinearMap.projectiveCharpolyRev`. -/
theorem projectiveCharpolyRev_smul [Module.Finite R M] [Module.Projective R M] (c : R)
    (f : Module.End R M) :
    projectiveCharpolyRev (c • f) = (projectiveCharpolyRev f).comp (C c * X) := by
  obtain ⟨m, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  rw [projectiveCharpolyRev_eq_charpolyRev_toMatrix (Pi.basisFun R (Fin m)) π σ h,
    projectiveCharpolyRev_eq_charpolyRev_toMatrix (Pi.basisFun R (Fin m)) π σ h,
    smul_comp, comp_smul, map_smul, Matrix.charpolyRev_smul]

end SmulAndShift

end LinearMap

namespace LinearEquiv

section Symm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- For an `R`-linear automorphism `e : M ≃ₗ[R] M` of a finite free `R`-module `M`, the
characteristic polynomial of `e.symm` equals
`(-1) ^ finrank R M * C (↑e.det⁻¹ : R) * (e : Module.End R M).charpoly.reverse`. -/
theorem charpoly_symm (e : M ≃ₗ[R] M) :
    (e.symm : Module.End R M).charpoly =
      (-1) ^ Module.finrank R M * C (↑e.det⁻¹ : R) * (e : Module.End R M).charpoly.reverse := by
  nontriviality R
  let b := Module.Free.chooseBasis R M
  have hmul : LinearMap.toMatrix b b (e : Module.End R M) *
      LinearMap.toMatrix b b (e.symm : Module.End R M) = 1 := by
    rw [← LinearMap.toMatrix_comp b b b, e.comp_symm, LinearMap.toMatrix_id]
  have hinv : LinearMap.toMatrix b b (e.symm : Module.End R M) =
      (LinearMap.toMatrix b b (e : Module.End R M))⁻¹ :=
    (Matrix.inv_eq_right_inv hmul).symm
  have hunit : IsUnit (LinearMap.toMatrix b b (e : Module.End R M)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact e.isUnit_det b b
  have hdet : Ring.inverse (LinearMap.toMatrix b b (e : Module.End R M)).det = (↑e.det⁻¹ : R) := by
    rw [LinearMap.det_toMatrix, ← LinearEquiv.coe_det, Ring.inverse_unit]
  rw [← LinearMap.charpoly_toMatrix (e.symm : Module.End R M) b,
    ← LinearMap.charpoly_toMatrix (e : Module.End R M) b, hinv,
    Matrix.charpoly_inv _ hunit, Matrix.reverse_charpoly,
    Module.finrank_eq_card_chooseBasisIndex, hdet]

end Symm

end LinearEquiv

namespace LinearMap

section UnitInverse

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `f, g : Module.End R M` satisfy `f * g = 1`, then `LinearMap.det f` is a unit in `R`. -/
theorem isUnit_det_of_mul_eq_one {f g : Module.End R M} (hfg : f * g = 1) :
    IsUnit (LinearMap.det f) :=
  IsUnit.of_mul_eq_one (LinearMap.det g) <| by
    rw [← map_mul, hfg, map_one]

/-- If `f, g : Module.End R M` are mutually inverse endomorphisms (`f * g = 1` and `g * f = 1`) of
a finite free `R`-module `M`, then `g.charpoly` is expressed in terms of `f.charpoly.reverse` and
`Ring.inverse (LinearMap.det f)` by
`g.charpoly = (-1) ^ finrank R M * C (Ring.inverse (LinearMap.det f)) * f.charpoly.reverse`. -/
theorem charpoly_of_mul_eq_one [Module.Free R M] [Module.Finite R M] {f g : Module.End R M}
    (hfg : f * g = 1) (hgf : g * f = 1) :
    g.charpoly =
      (-1) ^ Module.finrank R M * C (Ring.inverse (LinearMap.det f)) * f.charpoly.reverse := by
  let e : M ≃ₗ[R] M := LinearEquiv.ofLinearMap f g hfg hgf
  have he : (e : Module.End R M) = f := rfl
  have hesymm : (e.symm : Module.End R M) = g := rfl
  rw [← hesymm, e.charpoly_symm, he]
  congr 2
  rw [← he, ← LinearEquiv.coe_det, Ring.inverse_unit]

end UnitInverse

/-! ### Resultant spectral mapping and split eigenvalue formulas -/

private lemma toMatrix_aeval {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (f : Module.End R M) (p : R[X]) :
    toMatrix b b (aeval f p) = aeval (toMatrix b b f) p := by
  change toMatrixAlgEquiv b (aeval f p) = aeval (toMatrixAlgEquiv b f) p
  exact (Polynomial.aeval_algHom_apply (toMatrixAlgEquiv b).toAlgHom f p).symm

section Resultant

variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- **Resultant formula for determinants of endomorphism polynomials.** Over any commutative ring
`R` (without nontriviality assumptions), for an endomorphism `f` of a finite free `R`-module `M`
and a polynomial `p : R[X]` of degree at most `m`, `det (aeval f p)` equals the resultant
`Res_{finrank R M, m}(f.charpoly, p)`. -/
theorem det_aeval_eq_resultant (f : Module.End R M) (p : R[X]) {m : ℕ} (hm : p.natDegree ≤ m) :
    LinearMap.det (aeval f p) = f.charpoly.resultant p (Module.finrank R M) m := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let b := Module.Free.chooseBasis R M
  rw [← det_toMatrix b, toMatrix_aeval b f p, Matrix.det_aeval_eq_resultant _ _ hm,
    charpoly_toMatrix f b, Module.finrank_eq_card_chooseBasisIndex]

/-- **Resultant formula for characteristic polynomials of endomorphism polynomials.** Over any
commutative ring `R`, for an endomorphism `f` of a finite free `R`-module `M` and a polynomial
`p : R[X]` of degree at most `m`, `(aeval f p).charpoly` equals the resultant
`Res_{finrank R M, m}(f.charpoly(X), T - p(X))` over `R[T]`. -/
theorem charpoly_aeval_eq_resultant (f : Module.End R M) (p : R[X]) {m : ℕ}
    (hm : p.natDegree ≤ m) :
    (aeval f p).charpoly =
      (f.charpoly.map C).resultant (C X - p.map C) (Module.finrank R M) m := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let b := Module.Free.chooseBasis R M
  rw [← charpoly_toMatrix (aeval f p) b, toMatrix_aeval b f p,
    Matrix.charpoly_aeval_eq_resultant _ _ hm, charpoly_toMatrix f b,
    Module.finrank_eq_card_chooseBasisIndex]

/-- Over any commutative ring `R`, if `f : Module.End R M` and `g : Module.End R N` on finite free
`R`-modules have the same characteristic polynomial and equal `finrank`, then
`det (aeval f p) = det (aeval g p)` for every `p : R[X]`. -/
theorem det_aeval_eq_of_charpoly_eq_of_finrank_eq {f : Module.End R M} {g : Module.End R N}
    (hchar : f.charpoly = g.charpoly) (hrank : Module.finrank R M = Module.finrank R N)
    (p : R[X]) :
    LinearMap.det (aeval f p) = LinearMap.det (aeval g p) := by
  rw [det_aeval_eq_resultant f p le_rfl, det_aeval_eq_resultant g p le_rfl, hchar, hrank]

/-- Over any commutative ring `R`, if `f : Module.End R M` and `g : Module.End R N` on finite free
`R`-modules have the same characteristic polynomial and equal `finrank`, then
`(aeval f p).charpoly = (aeval g p).charpoly` for every `p : R[X]`. -/
theorem charpoly_aeval_eq_of_charpoly_eq_of_finrank_eq {f : Module.End R M} {g : Module.End R N}
    (hchar : f.charpoly = g.charpoly) (hrank : Module.finrank R M = Module.finrank R N)
    (p : R[X]) :
    (aeval f p).charpoly = (aeval g p).charpoly := by
  rw [charpoly_aeval_eq_resultant f p le_rfl, charpoly_aeval_eq_resultant g p le_rfl, hchar, hrank]

/-- Over a nontrivial commutative ring `R`, `f.charpoly = g.charpoly` alone implies
`Module.finrank R M = Module.finrank R N` and hence `det (aeval f p) = det (aeval g p)` for all
`p : R[X]`. -/
theorem det_aeval_eq_of_charpoly_eq [Nontrivial R] {f : Module.End R M} {g : Module.End R N}
    (hchar : f.charpoly = g.charpoly) (p : R[X]) :
    LinearMap.det (aeval f p) = LinearMap.det (aeval g p) := by
  refine det_aeval_eq_of_charpoly_eq_of_finrank_eq hchar ?_ p
  rw [← f.charpoly_natDegree, ← g.charpoly_natDegree, hchar]

/-- Over a nontrivial commutative ring `R`, `f.charpoly = g.charpoly` alone implies
`(aeval f p).charpoly = (aeval g p).charpoly` for all `p : R[X]`. -/
theorem charpoly_aeval_eq_of_charpoly_eq [Nontrivial R] {f : Module.End R M} {g : Module.End R N}
    (hchar : f.charpoly = g.charpoly) (p : R[X]) :
    (aeval f p).charpoly = (aeval g p).charpoly := by
  refine charpoly_aeval_eq_of_charpoly_eq_of_finrank_eq hchar ?_ p
  rw [← f.charpoly_natDegree, ← g.charpoly_natDegree, hchar]

end Resultant

section SplitsDomain

variable {K V : Type*} [CommRing K] [IsDomain K]
  [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]

/-- **Split spectral mapping for characteristic polynomials.** Over an integral domain `K`, if
`f.charpoly` splits on a finite free `K`-module `V`, then `(aeval f p).charpoly` factors as
`∏ (X - C (p.eval μ))` over the root multiset `f.charpoly.roots`. -/
theorem charpoly_aeval_eq_prod_roots_charpoly_of_splits {f : Module.End K V}
    (hf : f.charpoly.Splits) (p : K[X]) :
    (aeval f p).charpoly = (f.charpoly.roots.map fun μ ↦ X - C (p.eval μ)).prod := by
  let b := Module.Free.chooseBasis K V
  have hfb : (toMatrix b b f).charpoly.Splits := by rwa [charpoly_toMatrix]
  rw [← charpoly_toMatrix (aeval f p) b, toMatrix_aeval b f p,
    Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits hfb p, charpoly_toMatrix]

/-- Over an integral domain `K`, if `f.charpoly` splits, then `(aeval f p).charpoly` also splits
over `K` for every `p : K[X]`. -/
theorem splits_charpoly_aeval_of_splits {f : Module.End K V} (hf : f.charpoly.Splits) (p : K[X]) :
    (aeval f p).charpoly.Splits := by
  rw [charpoly_aeval_eq_prod_roots_charpoly_of_splits hf p]
  refine Splits.multisetProd fun q hq ↦ ?_
  obtain ⟨μ, -, rfl⟩ := Multiset.mem_map.mp hq
  exact Splits.X_sub_C _

/-- **Split spectral mapping for determinants.** Over an integral domain `K`, if `f.charpoly`
splits on a finite free `K`-module `V`, then `det (aeval f p)` equals the product of `p.eval μ`
over `μ ∈ f.charpoly.roots` counted with algebraic multiplicity. -/
theorem det_aeval_eq_prod_roots_charpoly_of_splits {f : Module.End K V}
    (hf : f.charpoly.Splits) (p : K[X]) :
    LinearMap.det (aeval f p) = (f.charpoly.roots.map p.eval).prod := by
  let b := Module.Free.chooseBasis K V
  have hfb : (toMatrix b b f).charpoly.Splits := by rwa [charpoly_toMatrix]
  rw [← det_toMatrix b, toMatrix_aeval b f p,
    Matrix.det_aeval_eq_prod_roots_charpoly_of_splits hfb p, charpoly_toMatrix]

/-- **Split spectral mapping for traces.** Over an integral domain `K`, if `f.charpoly` splits on a
finite free `K`-module `V`, then `trace K V (aeval f p)` equals the sum of `p.eval μ` over
`μ ∈ f.charpoly.roots` counted with algebraic multiplicity. -/
theorem trace_aeval_eq_sum_roots_charpoly_of_splits {f : Module.End K V}
    (hf : f.charpoly.Splits) (p : K[X]) :
    LinearMap.trace K V (aeval f p) = (f.charpoly.roots.map p.eval).sum := by
  let b := Module.Free.chooseBasis K V
  have hfb : (toMatrix b b f).charpoly.Splits := by rwa [charpoly_toMatrix]
  rw [trace_eq_matrix_trace K b, toMatrix_aeval b f p,
    Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hfb p, charpoly_toMatrix]

/-- Over an integral domain `K`, if `f.charpoly` splits on a finite free `K`-module `V`, then for
every `k : ℕ` the characteristic polynomial of `f ^ k` is
`∏ (X - C (μ ^ k))` over `μ ∈ f.charpoly.roots`. -/
theorem charpoly_pow_eq_prod_roots_charpoly_of_splits {f : Module.End K V}
    (hf : f.charpoly.Splits) (k : ℕ) :
    (f ^ k).charpoly = (f.charpoly.roots.map fun μ ↦ X - C (μ ^ k)).prod := by
  have h := charpoly_aeval_eq_prod_roots_charpoly_of_splits hf (X ^ k)
  simpa only [map_pow, aeval_X, eval_pow, eval_X] using h

end SplitsDomain

section IsAlgClosed

variable {K V : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over an algebraically closed field `K`, `(aeval f p).charpoly` factors as
`∏ (X - C (p.eval μ))` over the characteristic roots `μ ∈ f.charpoly.roots`. -/
theorem charpoly_aeval_eq_prod_roots_charpoly (f : Module.End K V) (p : K[X]) :
    (aeval f p).charpoly = (f.charpoly.roots.map fun μ ↦ X - C (p.eval μ)).prod :=
  charpoly_aeval_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _) p

/-- Over an algebraically closed field `K`, `det (aeval f p)` equals the product of `p.eval μ`
over `μ ∈ f.charpoly.roots` counted with algebraic multiplicity. -/
theorem det_aeval_eq_prod_roots_charpoly (f : Module.End K V) (p : K[X]) :
    LinearMap.det (aeval f p) = (f.charpoly.roots.map p.eval).prod :=
  det_aeval_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _) p

/-- Over an algebraically closed field `K`, `trace K V (aeval f p)` equals the sum of `p.eval μ`
over `μ ∈ f.charpoly.roots` counted with algebraic multiplicity. -/
theorem trace_aeval_eq_sum_roots_charpoly (f : Module.End K V) (p : K[X]) :
    LinearMap.trace K V (aeval f p) = (f.charpoly.roots.map p.eval).sum :=
  trace_aeval_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _) p

end IsAlgClosed

end LinearMap

/-! ### Indexed products, direct sums, short exact sequences, and intertwiners -/

namespace LinearMap

/-- For a finite family `(M i)_{i : ι}` of finite free `R`-modules and componentwise endomorphisms
`f : ∀ i, Module.End R (M i)`, the characteristic polynomial of `LinearMap.piMap f` on `∀ i, M i`
is `∏ i, (f i).charpoly`. -/
@[simp]
theorem charpoly_piMap {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
    (f : ∀ i, Module.End R (M i)) :
    (LinearMap.piMap f).charpoly = ∏ i, (f i).charpoly := by
  classical
  let b : ∀ i, Basis (Module.Free.ChooseBasisIndex R (M i)) R (M i) :=
    fun i ↦ Module.Free.chooseBasis R (M i)
  rw [← charpoly_toMatrix (LinearMap.piMap f) (Pi.basis b),
    toMatrix_piMap b b f, Matrix.charpoly_blockDiagonal']
  exact Finset.prod_congr rfl fun i _ ↦ charpoly_toMatrix (f i) (b i)

end LinearMap

namespace DirectSum

/-- For a finite family `(M i)_{i : ι}` of finite free `R`-modules and componentwise endomorphisms
`f : ∀ i, Module.End R (M i)`, the characteristic polynomial of `DirectSum.lmap f` on `⨁ i, M i`
is `∏ i, (f i).charpoly`. -/
@[simp]
theorem charpoly_lmap {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
    (f : ∀ i, Module.End R (M i)) :
    (DirectSum.lmap f).charpoly = ∏ i, (f i).charpoly := by
  classical
  let e : (⨁ i, M i) ≃ₗ[R] ∀ i, M i := DirectSum.linearEquivFunOnFintype R ι M
  have hconj : e.conj (DirectSum.lmap f) = LinearMap.piMap f := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    change DirectSum.lmap f (e.symm x) i = f i (x i)
    rw [DirectSum.lmap_apply]
    exact congrArg (f i) (congr_fun (e.apply_symm_apply x) i)
  rw [← e.charpoly_conj (DirectSum.lmap f), hconj, LinearMap.charpoly_piMap]

end DirectSum

section ExactFreeness

variable {R N M Q : Type*} [Ring R]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]

/-- Exactness of `0 → ker T → M → range T → 0` for any `R`-linear map `T : M →ₗ[R] Q`. -/
private lemma exact_subtype_ker_rangeRestrict (T : M →ₗ[R] Q) :
    Function.Exact (LinearMap.ker T).subtype T.rangeRestrict := by
  intro x
  simp [Subtype.ext_iff]

/-- For any `R`-linear map `T : M →ₗ[R] Q` with free kernel and free range, the domain `M` is free
over `R`. -/
theorem Module.Free.of_ker_range (T : M →ₗ[R] Q) [Module.Free R (LinearMap.ker T)]
    [Module.Free R (LinearMap.range T)] : Module.Free R M :=
  Module.Free.of_exact (LinearMap.ker T).injective_subtype T.surjective_rangeRestrict
    (exact_subtype_ker_rangeRestrict T)

/-- For any `R`-linear map `T : M →ₗ[R] Q` with finitely generated kernel and finitely generated
range, the domain `M` is finitely generated over `R`. -/
theorem Module.Finite.of_ker_range (T : M →ₗ[R] Q) [Module.Finite R (LinearMap.ker T)]
    [Module.Finite R (LinearMap.range T)] : Module.Finite R M :=
  Module.Finite.of_exact (exact_subtype_ker_rangeRestrict T) T.surjective_rangeRestrict

end ExactFreeness

namespace LinearMap

section ExactAndIntertwining

variable {R : Type*} [CommRing R]

/-- **Multiplicativity of characteristic polynomials on short exact sequences.** Given a short
exact sequence `0 → N --j--> M --π--> Q → 0` of `R`-modules with `N` and `Q` finitely generated
and free over a commutative ring `R`, `M` is automatically finitely generated and free over `R`
(`Module.Free.of_exact`, `Module.Finite.of_exact`), and for any endomorphisms `fN`, `f`, `fQ`
satisfying `f ∘ₗ j = j ∘ₗ fN` and `π ∘ₗ f = fQ ∘ₗ π`, one has
`f.charpoly = fN.charpoly * fQ.charpoly`. -/
theorem charpoly_eq_mul_of_exact {N M Q : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    [Module.Free R N] [Module.Finite R N] [Module.Free R Q] [Module.Finite R Q]
    {j : N →ₗ[R] M} {π : M →ₗ[R] Q}
    (hj : Function.Injective j) (hπ : Function.Surjective π) (hex : Function.Exact j π)
    {f : Module.End R M} {fN : Module.End R N} {fQ : Module.End R Q}
    (hN : f ∘ₗ j = j ∘ₗ fN) (hQ : π ∘ₗ f = fQ ∘ₗ π) :
    have : Module.Free R M := Module.Free.of_exact hj hπ hex
    have : Module.Finite R M := Module.Finite.of_exact hex hπ
    f.charpoly = fN.charpoly * fQ.charpoly := by
  have : Module.Free R M := Module.Free.of_exact hj hπ hex
  have : Module.Finite R M := Module.Finite.of_exact hex hπ
  let W : Submodule R M := range j
  let eN : N ≃ₗ[R] W := LinearEquiv.ofInjective j hj
  have hker : ker π = W := exact_iff.mp hex
  let eQ : (M ⧸ W) ≃ₗ[R] Q :=
    (Submodule.quotEquivOfEq W (ker π) hker.symm).trans (π.quotKerEquivOfSurjective hπ)
  have : Module.Free R W := Module.Free.of_equiv eN
  have : Module.Finite R W := Module.Finite.equiv eN
  have : Module.Free R (M ⧸ W) := Module.Free.of_equiv eQ.symm
  have : Module.Finite R (M ⧸ W) := Module.Finite.equiv eQ.symm
  have hW : W ≤ W.comap f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨fN x, (DFunLike.congr_fun hN x).symm⟩
  have hconjN : eN.conj fN = f.restrict hW := by
    refine LinearMap.ext fun y ↦ Subtype.ext ?_
    obtain ⟨x, rfl⟩ := eN.surjective y
    change (eN (fN (eN.symm (eN x))) : M) = f (eN x : M)
    rw [eN.symm_apply_apply]
    exact (DFunLike.congr_fun hN x).symm
  have hconjQ : eQ.symm.conj fQ = W.mapQ W f hW := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective W q
    apply eQ.injective
    simpa [eQ] using (DFunLike.congr_fun hQ m).symm
  change f.charpoly = fN.charpoly * fQ.charpoly
  rw [charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hW,
    ← hconjN, ← hconjQ, eN.charpoly_conj, eQ.symm.charpoly_conj]

/-- If `T : V →ₗ[R] W` intertwines `A : Module.End R V` with `B : Module.End R W` and `ker T` and
`range T` are finite free `R`-modules, then `V` is finite free over `R` and
`A.charpoly = hf.kerEndo.charpoly * hf.rangeEndo.charpoly`. -/
theorem IsIntertwining.charpoly_kerEndo_mul_rangeEndo {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T)
    [Module.Free R (ker T)] [Module.Finite R (ker T)]
    [Module.Free R (range T)] [Module.Finite R (range T)] :
    have : Module.Free R V := Module.Free.of_ker_range T
    have : Module.Finite R V := Module.Finite.of_ker_range T
    A.charpoly = hf.kerEndo.charpoly * hf.rangeEndo.charpoly := by
  have hker : A ∘ₗ (ker T).subtype = (ker T).subtype ∘ₗ hf.kerEndo := by
    ext x
    rfl
  have hrange : T.rangeRestrict ∘ₗ A = hf.rangeEndo ∘ₗ T.rangeRestrict := by
    ext x
    exact (hf.apply x).symm
  exact charpoly_eq_mul_of_exact (ker T).injective_subtype T.surjective_rangeRestrict
    (exact_subtype_ker_rangeRestrict T) hker hrange

/-- If `T : V →ₗ[R] W` intertwines `A : Module.End R V` with `B : Module.End R W` and `range T`
and `W ⧸ range T` are finite free `R`-modules, then `W` is finite free over `R` and
`B.charpoly = hf.rangeEndo.charpoly * hf.cokerEndo.charpoly`. -/
theorem IsIntertwining.charpoly_rangeEndo_mul_cokerEndo {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T)
    [Module.Free R (range T)] [Module.Finite R (range T)]
    [Module.Free R (W ⧸ range T)] [Module.Finite R (W ⧸ range T)] :
    have : Module.Free R W := Module.Free.of_submodule_quotient (range T)
    have : Module.Finite R W := Module.Finite.of_submodule_quotient (range T)
    B.charpoly = hf.rangeEndo.charpoly * hf.cokerEndo.charpoly := by
  have hrange : B ∘ₗ (range T).subtype = (range T).subtype ∘ₗ hf.rangeEndo := by
    ext y
    rfl
  have hcoker : (range T).mkQ ∘ₗ B = hf.cokerEndo ∘ₗ (range T).mkQ := by
    ext y
    rfl
  exact charpoly_eq_mul_of_exact (range T).injective_subtype
    (Submodule.Quotient.mk_surjective (range T)) (exact_subtype_mkQ (range T)) hrange hcoker

/-- **Intertwining kernel--cokernel characteristic polynomial identity.** If `T : V →ₗ[R] W`
intertwines `A : Module.End R V` and `B : Module.End R W` and `ker T`, `range T`, and
`W ⧸ range T` are finite free `R`-modules, then `V` and `W` are finite free `R`-modules and
`A.charpoly * hf.cokerEndo.charpoly = B.charpoly * hf.kerEndo.charpoly`. -/
theorem IsIntertwining.charpoly_mul_cokerEndo_eq {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T)
    [Module.Free R (ker T)] [Module.Finite R (ker T)]
    [Module.Free R (range T)] [Module.Finite R (range T)]
    [Module.Free R (W ⧸ range T)] [Module.Finite R (W ⧸ range T)] :
    have : Module.Free R V := Module.Free.of_ker_range T
    have : Module.Finite R V := Module.Finite.of_ker_range T
    have : Module.Free R W := Module.Free.of_submodule_quotient (range T)
    have : Module.Finite R W := Module.Finite.of_submodule_quotient (range T)
    A.charpoly * hf.cokerEndo.charpoly = B.charpoly * hf.kerEndo.charpoly := by
  have hA := hf.charpoly_kerEndo_mul_rangeEndo
  have hB := hf.charpoly_rangeEndo_mul_cokerEndo
  have : Module.Free R V := Module.Free.of_ker_range T
  have : Module.Finite R V := Module.Finite.of_ker_range T
  have : Module.Free R W := Module.Free.of_submodule_quotient (range T)
  have : Module.Finite R W := Module.Finite.of_submodule_quotient (range T)
  change A.charpoly * hf.cokerEndo.charpoly = B.charpoly * hf.kerEndo.charpoly
  rw [hA, hB]
  ring

end ExactAndIntertwining

/-! ### Minimal-polynomial power divisibility and shared irreducible factors over fields -/

section MinpolyRadical

universe u w

variable {K : Type u} {V : Type w} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Minimal-polynomial power bound for the characteristic polynomial.** Over any field `K`, for
every endomorphism `f` of a finite-dimensional `K`-vector space `V`, `f.charpoly` divides
`minpoly K f ^ finrank K V`. -/
theorem charpoly_dvd_minpoly_pow (f : Module.End K V) :
    f.charpoly ∣ minpoly K f ^ Module.finrank K V := by
  suffices ∀ n (W : Type w) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = n → ∀ g : Module.End K W, g.charpoly ∣ minpoly K g ^ n from
    this (Module.finrank K V) V rfl f
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ hn g
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : Subsingleton W := Module.finrank_zero_iff.mp hn
      rw [pow_zero]
      have h1 : g.charpoly = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero g.charpoly_monic
          (g.charpoly_natDegree.trans hn)
      rw [h1]
    · have : Nontrivial W := Module.nontrivial_of_finrank_pos (hn ▸ hn_pos)
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      let U : Submodule K W := g.krylovSubmodule v
      have hvU : v ∈ U := g.mem_krylovSubmodule_self v
      have : Nontrivial U := ⟨⟨0, U.zero_mem⟩, ⟨v, hvU⟩,
        fun h ↦ hv (congrArg Subtype.val h).symm⟩
      have hU_pos : 0 < Module.finrank K U := Module.finrank_pos
      have hinv : U ≤ U.comap g := g.krylovSubmodule_mem_invtSubmodule v
      have hchar := charpoly_eq_charpoly_restrict_mul_charpoly_mapQ U g hinv
      let gU : Module.End K U := g.restrict hinv
      have hcyc : gU.IsCyclicVector ⟨v, hvU⟩ := by
        rw [Module.End.isCyclicVector_iff_span_eq_top, eq_top_iff]
        rintro ⟨x, hx⟩ -
        have hmap : Submodule.map U.subtype
            (Submodule.span K (Set.range fun k : ℕ ↦ (gU ^ k) ⟨v, hvU⟩)) = U := by
          rw [Submodule.map_span, ← Set.range_comp]
          change Submodule.span K (Set.range fun k : ℕ ↦ U.subtype ((gU ^ k) ⟨v, hvU⟩)) = U
          have hpow : ∀ k : ℕ, U.subtype ((gU ^ k) ⟨v, hvU⟩) = (g ^ k) v := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
              exact congrArg g ihk
          simp_rw [hpow]
          exact (g.krylovSubmodule_def v).symm
        have hmem : x ∈ Submodule.map U.subtype
            (Submodule.span K (Set.range fun k : ℕ ↦ (gU ^ k) ⟨v, hvU⟩)) :=
          hmap.symm ▸ hx
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmem
        have hyx' : y = ⟨x, hx⟩ := Subtype.ext hyx
        exact hyx' ▸ hy
      have h_restrict_dvd : gU.charpoly ∣ minpoly K g := by
        rw [← hcyc.minpoly_eq_charpoly]
        refine minpoly.dvd K gU ?_
        ext ⟨x, hx⟩
        have hint : IsIntertwining gU g U.subtype := by
          ext y; rfl
        have hcomm := (hint.aeval (minpoly K g)).apply ⟨x, hx⟩
        simpa [minpoly.aeval K g] using hcomm.symm
      have hfinQ : Module.finrank K (W ⧸ U) < n := by
        have hadd := Submodule.finrank_quotient_add_finrank U
        omega
      let gQ : Module.End K (W ⧸ U) := U.mapQ U g hinv
      have hQ_char : gQ.charpoly ∣ minpoly K gQ ^ Module.finrank K (W ⧸ U) :=
        ih (Module.finrank K (W ⧸ U)) hfinQ (W ⧸ U) rfl gQ
      have hQ_min : minpoly K gQ ∣ minpoly K g := by
        refine minpoly.dvd K gQ ?_
        refine LinearMap.ext fun q ↦ ?_
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U q
        have hint : IsIntertwining g gQ U.mkQ := by
          ext y; rfl
        have hcomm := (hint.aeval (minpoly K g)).apply x
        simpa [minpoly.aeval K g] using hcomm
      have hQ_dvd : gQ.charpoly ∣ minpoly K g ^ (n - 1) :=
        hQ_char.trans ((pow_dvd_pow_of_dvd hQ_min _).trans
          (pow_dvd_pow (minpoly K g) (by omega)))
      rw [hchar, show n = 1 + (n - 1) by omega, pow_add, pow_one]
      exact mul_dvd_mul h_restrict_dvd hQ_dvd

/-- Over a field `K`, an irreducible polynomial `p : K[X]` divides `f.charpoly` if and only if `p`
divides `minpoly K f`. -/
theorem dvd_charpoly_iff_dvd_minpoly (f : Module.End K V) {p : K[X]} (hp : Irreducible p) :
    p ∣ f.charpoly ↔ p ∣ minpoly K f :=
  ⟨fun h ↦ hp.prime.dvd_of_dvd_pow (h.trans (charpoly_dvd_minpoly_pow f)),
    fun h ↦ h.trans (minpoly_dvd_charpoly f)⟩

/-- Over a field `K` on any finite-dimensional `K`-vector space `V` (including `finrank K V = 0`,
where `f.charpoly = minpoly K f = 1`), a polynomial `q : K[X]` is coprime to `f.charpoly` if and
only if `q` is coprime to `minpoly K f`. -/
theorem isCoprime_charpoly_iff (f : Module.End K V) {q : K[X]} :
    IsCoprime q f.charpoly ↔ IsCoprime q (minpoly K f) :=
  ⟨fun hcop ↦ hcop.of_isCoprime_of_dvd_right (minpoly_dvd_charpoly f),
    fun hcop ↦ (hcop.pow_right (n := Module.finrank K V)).of_isCoprime_of_dvd_right
      (charpoly_dvd_minpoly_pow f)⟩

/-- Symmetric form of `LinearMap.isCoprime_charpoly_iff` with `f.charpoly` on the left:
`IsCoprime f.charpoly q ↔ IsCoprime (minpoly K f) q`. -/
theorem isCoprime_charpoly_left_iff (f : Module.End K V) {q : K[X]} :
    IsCoprime f.charpoly q ↔ IsCoprime (minpoly K f) q := by
  rw [isCoprime_comm, isCoprime_charpoly_iff, isCoprime_comm]

/-- On a positive-dimensional space `1 ≤ finrank K V`, `minpoly K f` has positive degree and
non-vacuously shares the same coprime polynomials as `f.charpoly` (whereas in dimension `0` both
polynomials equal `1`). -/
theorem isCoprime_charpoly_iff_of_one_le_finrank (f : Module.End K V) {q : K[X]}
    (hV : 1 ≤ Module.finrank K V) :
    0 < (minpoly K f).natDegree ∧ (IsCoprime q f.charpoly ↔ IsCoprime q (minpoly K f)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  exact ⟨minpoly.natDegree_pos (isIntegral f), isCoprime_charpoly_iff f⟩

end MinpolyRadical

/-! ### Concrete rank-3 separation witness (`charpoly ≠ minpoly`) -/

section SeparationWitness

/-- Nilpotent endomorphism of `Fin 3 → K` sending `(v₀, v₁, v₂)` to `(v₁, 0, 0)`, representing a
single `2 × 2` Jordan block plus a `1 × 1` zero block. -/
def finThreeNilpotent (K : Type*) [Semiring K] : Module.End K (Fin 3 → K) where
  toFun v := ![v 1, 0, 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Explicit vector formula for `LinearMap.finThreeNilpotent`. -/
theorem finThreeNilpotent_def (K : Type*) [Semiring K] (v : Fin 3 → K) :
    finThreeNilpotent K v = ![v 1, 0, 0] :=
  rfl

/-- The `0`-th coordinate of `finThreeNilpotent K v` equals `v 1`. -/
@[simp, grind =]
theorem finThreeNilpotent_apply_zero {K : Type*} [Semiring K] (v : Fin 3 → K) :
    finThreeNilpotent K v 0 = v 1 :=
  rfl

/-- The `1`-st coordinate of `finThreeNilpotent K v` vanishes. -/
@[simp, grind =]
theorem finThreeNilpotent_apply_one {K : Type*} [Semiring K] (v : Fin 3 → K) :
    finThreeNilpotent K v 1 = 0 :=
  rfl

/-- The `2`-nd coordinate of `finThreeNilpotent K v` vanishes. -/
@[simp, grind =]
theorem finThreeNilpotent_apply_two {K : Type*} [Semiring K] (v : Fin 3 → K) :
    finThreeNilpotent K v 2 = 0 :=
  rfl

/-- Over any commutative ring `R`, `finThreeNilpotent R` has characteristic polynomial `X ^ 3`. -/
theorem charpoly_finThreeNilpotent (R : Type*) [CommRing R] :
    (finThreeNilpotent R).charpoly = X ^ 3 := by
  let b := Pi.basisFun R (Fin 3)
  rw [← charpoly_toMatrix (finThreeNilpotent R) b]
  have htri : (toMatrix b b (finThreeNilpotent R)).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b]
  have hdiag : ∀ i : Fin 3, toMatrix b b (finThreeNilpotent R) i i = 0 := by
    intro i
    fin_cases i <;> simp [b]
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  simp_rw [hdiag, map_zero, sub_zero]
  rw [Fin.prod_univ_three]
  ring

/-- Over any field `K`, `finThreeNilpotent K` has minimal polynomial `X ^ 2`. -/
theorem minpoly_finThreeNilpotent (K : Type*) [Field K] :
    minpoly K (finThreeNilpotent K) = X ^ 2 := by
  have hsq : (finThreeNilpotent K) ^ 2 = 0 := by
    ext v i
    fin_cases i <;> simp [sq]
  have hne : finThreeNilpotent K ≠ 0 := by
    intro h0
    have h1 := congr_fun (DFunLike.congr_fun h0 ![0, 1, 0]) 0
    exact one_ne_zero h1
  have hdvd : minpoly K (finThreeNilpotent K) ∣ X ^ 2 := by
    refine minpoly.dvd K _ ?_
    simpa only [map_pow, aeval_X] using hsq
  obtain ⟨k, hk, hassoc⟩ := (dvd_prime_pow prime_X 2).mp hdvd
  have hmon : (minpoly K (finThreeNilpotent K)).Monic :=
    minpoly.monic (isIntegral _)
  have heq : minpoly K (finThreeNilpotent K) = X ^ k :=
    eq_of_monic_of_associated hmon (monic_X_pow k) hassoc
  interval_cases k
  · exfalso
    have h1 := minpoly.aeval K (finThreeNilpotent K)
    rw [heq, pow_zero, map_one] at h1
    have h10 := congr_fun (DFunLike.congr_fun h1 ![1, 0, 0]) 0
    exact one_ne_zero h10
  · exfalso
    have h1 := minpoly.aeval K (finThreeNilpotent K)
    rw [heq, pow_one, aeval_X] at h1
    exact hne h1
  · exact heq

/-- Over any field `K`, `finThreeNilpotent K` on `Fin 3 → K` witnesses a strict intermediate
characteristic polynomial: `minpoly K f = X ^ 2` strictly divides `f.charpoly = X ^ 3`, which in
turn strictly divides `minpoly K f ^ finrank K (Fin 3 → K) = X ^ 6`. -/
theorem exists_fin_three_charpoly_ne_minpoly (K : Type*) [Field K] :
    ∃ f : Module.End K (Fin 3 → K),
      f.charpoly ≠ minpoly K f ∧
      minpoly K f ∣ f.charpoly ∧
      f.charpoly ∣ minpoly K f ^ Module.finrank K (Fin 3 → K) ∧
      f.charpoly ≠ minpoly K f ^ Module.finrank K (Fin 3 → K) := by
  refine ⟨finThreeNilpotent K, ?_, minpoly_dvd_charpoly _, charpoly_dvd_minpoly_pow _, ?_⟩
  · rw [charpoly_finThreeNilpotent, minpoly_finThreeNilpotent]
    intro h
    have hd := congrArg Polynomial.natDegree h
    simp at hd
  · rw [charpoly_finThreeNilpotent, minpoly_finThreeNilpotent, Module.finrank_fin_fun, ← pow_mul]
    intro h
    have hd := congrArg Polynomial.natDegree h
    simp at hd

end SeparationWitness

end LinearMap
