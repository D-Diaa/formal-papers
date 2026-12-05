/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.FunctionField.ArtinSchreier
public import PaperLib.FieldTheory.FunctionField.Cartier
import PaperLib.FieldTheory.FunctionField.GroenBound.MonomialRank

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Cartier–Manin Matrices and Groen's Higher-Iterate Bounds on Artin–Schreier Curves

Over a perfect field `k` of prime characteristic `p`, this module establishes the explicit
first-iterate Cartier–Manin matrix for general one-point polynomial Artin–Schreier function fields
`y ^ p - y = f(x)` (`p ∤ deg f`), proves unconditionally under standard Lean axioms that the
monomial curve `y ^ p - y = x ^ (deg f)` minimizes `rk(C)` and maximizes `dim_k ker(C)` among all
polynomials `f` of the same degree, proves the higher-iterate bounds unconditionally for `r ≤ 1`
and for small heights `deg f ∈ {2, p + 1}`, exhibits an explicit degree-`8` counterexample over
`ZMod 5` showing that monomial extremality fails at `r = 2` when `deg f` is not of the form
`p ^ h + 1`, and proves Groen's higher-iterate kernel-dimension and rank bounds for
`deg f = p ^ h + 1` unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FunctionField.ArtinSchreierPoly.monomialAlgEquiv`: `k`-algebra isomorphism between
  `TauCeti.ArtinSchreierMonomial.FunctionField k p m` and
  `TauCeti.ArtinSchreierPoly.FunctionField k p (X ^ m)`.
* `PaperLib.FunctionField.ArtinSchreierPoly.poleWeight`: pole-order weight `p * (u + 1) + τ * d`
  of a differential `x ^ u y ^ τ dx`.
* `PaperLib.FunctionField.ArtinSchreierPoly.monomialCartierImageFinset`: target exponent pairs in
  `holomorphicExpFinset p d` occurring in the image of `regularCartier` on `y ^ p - y = x ^ d`.
* `PaperLib.FunctionField.ArtinSchreierPoly.counterexamplePolyFiveEight`: explicit degree-`8`
  polynomial over `ZMod 5` witnessing failure of monomial extremality at `r = 2`.

## Main results

* `PaperLib.FunctionField.ArtinSchreierPoly.equationPolynomial_X_pow`,
  `PaperLib.FunctionField.ArtinSchreierPoly.cartierRank_X_pow`,
  `PaperLib.FunctionField.ArtinSchreierPoly.cartierKerDim_X_pow`: equality of all higher Cartier
  ranks and kernel dimensions between `y ^ p - y = x ^ m` models.
* `PaperLib.FunctionField.ArtinSchreierPoly.genY_pow`,
  `PaperLib.FunctionField.ArtinSchreierPoly.weilCartier_monomialWeilDiff`,
  `PaperLib.FunctionField.ArtinSchreierPoly.repr_regularCartier_holomorphicMonomialBasis`,
  `PaperLib.FunctionField.ArtinSchreierPoly.cartierMatrix_holomorphicMonomialBasis_one_apply`:
  general Cartier expansion and explicit Cartier–Manin matrix entries in `holomorphicMonomialBasis`.
* `PaperLib.FunctionField.ArtinSchreierPoly.cartierRank_monomial_one_eq_card`,
  `PaperLib.FunctionField.ArtinSchreierPoly.cartierRank_one_ge_monomial`,
  `PaperLib.FunctionField.ArtinSchreierPoly.cartierKerDim_one_le_monomial`: pole-weight
  triangularity proof of the unconditional first-iterate bound for all `p ∤ deg f`.
* `PaperLib.FunctionField.ArtinSchreierPoly.cartierKerDim_le_monomial_of_le_one`,
  `PaperLib.FunctionField.ArtinSchreierPoly.cartierKerDim_le_monomial_of_natDegree_eq_two`,
  `PaperLib.FunctionField.ArtinSchreierPoly.cartierKerDim_le_monomial_of_natDegree_eq_add_one`:
  base cases `r ≤ 1`, `deg f = 2`, and `deg f = p + 1`.
* `PaperLib.FunctionField.exists_artinSchreierPoly_cartierRank_two_lt_monomial` (and
  `ArtinSchreierPoly.cartierRank_counterexamplePolyFiveEight_two_lt_monomial`,
  `ArtinSchreierPoly.cartierKerDim_monomial_lt_counterexamplePolyFiveEight_two`): sharpness
  counterexample (`p = 5`, `deg f = 8 ≠ 5 ^ h + 1`, `r = 2`) with `rk(C_f ^ 2) = 1 < 2`.
* `PaperLib.FunctionField.groen_artinSchreier_cartierKerDim_le_monomial`,
  `PaperLib.FunctionField.groen_artinSchreier_cartierRank_ge_monomial`,
  `PaperLib.FunctionField.groen_artinSchreier_cartierKerDim_le_X_pow_add_one`,
  `PaperLib.FunctionField.groen_artinSchreier_cartierRank_ge_X_pow_add_one`: Groen's higher-iterate
  Cartier kernel-dimension and rank bounds for `deg f = p ^ h + 1`.

## References

* S. R. Groen, *Powers of the Cartier operator on Artin–Schreier covers*, Int. J. Number Theory
  **20** (2024), no. 7, 1901–1941, `doi:10.1142/s1793042124500945`, `arXiv:2208.06504`.
* J. Booher and B. Cais, *$a$-numbers of curves in Artin–Schreier covers*, Algebra Number Theory
  **14** (2020), no. 3, 587–641, `doi:10.2140/ant.2020.14.587`.
* A. Elkin, *The rank of the Cartier operator on cyclic covers of the projective line*, J. Algebra
  **327** (2010), 1–12, `doi:10.1016/j.jalgebra.2010.09.046`.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Grad. Texts in Math. **254**,
  Springer, 2009, `doi:10.1007/978-3-540-76878-4`.
-/

public section

noncomputable section

namespace PaperLib.FunctionField

open TauCeti
open Module _root_.Polynomial AlgebraicGeometry
open scoped _root_.IntermediateField

namespace ArtinSchreierPoly

open TauCeti.ArtinSchreierPoly

/-! ### 1. Monomial comparison (`ArtinSchreierMonomial` vs `ArtinSchreierPoly (X ^ m)`) -/

section MonomialComparison

/-- For any prime `p`, `p` does not divide `p + 1`. -/
theorem not_dvd_add_one (p : ℕ) [Fact p.Prime] : ¬ p ∣ (p + 1) :=
  fun hdvd ↦ (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hdvd)

/-- Over any nontrivial semiring `k`, `¬ p ∣ m` implies `¬ p ∣ ((X : k[X]) ^ m).natDegree`. -/
theorem not_dvd_natDegree_X_pow (k : Type*) [Semiring k] [Nontrivial k]
    (p m : ℕ) [hm : Fact (¬ p ∣ m)] :
    ¬ p ∣ ((X : k[X]) ^ m).natDegree := by
  rw [natDegree_X_pow]
  exact hm.out

/-- The defining polynomial of `ArtinSchreierPoly` at `(X : k[X]) ^ m` coincides with
`ArtinSchreierMonomial.equationPolynomial k p m`. -/
theorem equationPolynomial_X_pow (k : Type*) [Field k] (p m : ℕ) :
    equationPolynomial k p ((X : k[X]) ^ m) = ArtinSchreierMonomial.equationPolynomial k p m := by
  rw [equationPolynomial_def, ArtinSchreierMonomial.equationPolynomial_def, map_pow,
    RatFunc.algebraMap_X]

/-- Irreducibility of `ArtinSchreierPoly.equationPolynomial k p (X ^ m)` from `Fact (¬ p ∣ m)`. -/
theorem irreducible_equationPolynomial_X_pow (k : Type*) [Field k] (p m : ℕ)
    [Fact p.Prime] [CharP k p] [Fact (¬ p ∣ m)] :
    Irreducible (equationPolynomial k p ((X : k[X]) ^ m)) := by
  rw [equationPolynomial_X_pow]
  exact (inferInstance : Fact (Irreducible (ArtinSchreierMonomial.equationPolynomial k p m))).out

local instance instFactIrreducibleEquationPolynomialXPow (k : Type*) [Field k] (p m : ℕ)
    [Fact p.Prime] [CharP k p] [Fact (¬ p ∣ m)] :
    Fact (Irreducible (equationPolynomial k p ((X : k[X]) ^ m))) :=
  ⟨irreducible_equationPolynomial_X_pow k p m⟩

/-- Canonical `k`-algebra isomorphism between `ArtinSchreierMonomial.FunctionField k p m` and
`ArtinSchreierPoly.FunctionField k p (X ^ m)` identifying the coordinates `x` and `y`. -/
@[expose] def monomialAlgEquiv (k : Type*) [Field k] (p m : ℕ) :
    ArtinSchreierMonomial.FunctionField k p m ≃ₐ[k] FunctionField k p (X ^ m) :=
  (AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (ArtinSchreierMonomial.equationPolynomial k p m)
      (Algebra.ofId (RatFunc k) (FunctionField k p (X ^ m)))
      (AdjoinRoot.root (equationPolynomial k p ((X : k[X]) ^ m)))
      (by
        rw [← equationPolynomial_X_pow k p m]
        exact AdjoinRoot.eval₂_root (equationPolynomial k p ((X : k[X]) ^ m))))
    (AdjoinRoot.liftAlgHom (equationPolynomial k p ((X : k[X]) ^ m))
      (Algebra.ofId (RatFunc k) (ArtinSchreierMonomial.FunctionField k p m))
      (AdjoinRoot.root (ArtinSchreierMonomial.equationPolynomial k p m))
      (by
        rw [equationPolynomial_X_pow k p m]
        exact AdjoinRoot.eval₂_root (ArtinSchreierMonomial.equationPolynomial k p m)))
    (AdjoinRoot.algHom_ext <| by
      rw [AlgHom.comp_apply, AlgHom.id_apply, AdjoinRoot.liftAlgHom_root,
        AdjoinRoot.liftAlgHom_root])
    (AdjoinRoot.algHom_ext <| by
      rw [AlgHom.comp_apply, AlgHom.id_apply, AdjoinRoot.liftAlgHom_root,
        AdjoinRoot.liftAlgHom_root])).restrictScalars k

@[grind =]
theorem monomialAlgEquiv_algebraMap_ratFunc (k : Type*) [Field k] (p m : ℕ) (r : RatFunc k) :
    monomialAlgEquiv k p m (algebraMap (RatFunc k) (ArtinSchreierMonomial.FunctionField k p m) r) =
      algebraMap (RatFunc k) (FunctionField k p (X ^ m)) r :=
  AdjoinRoot.liftAlgHom_of (ArtinSchreierMonomial.equationPolynomial k p m)
    (Algebra.ofId (RatFunc k) (FunctionField k p (X ^ m)))
    (AdjoinRoot.root (equationPolynomial k p ((X : k[X]) ^ m)))
    (by
      rw [← equationPolynomial_X_pow k p m]
      exact AdjoinRoot.eval₂_root (equationPolynomial k p ((X : k[X]) ^ m))) r

@[grind =]
theorem monomialAlgEquiv_symm_algebraMap_ratFunc (k : Type*) [Field k] (p m : ℕ) (r : RatFunc k) :
    (monomialAlgEquiv k p m).symm (algebraMap (RatFunc k) (FunctionField k p (X ^ m)) r) =
      algebraMap (RatFunc k) (ArtinSchreierMonomial.FunctionField k p m) r :=
  AdjoinRoot.liftAlgHom_of (equationPolynomial k p ((X : k[X]) ^ m))
    (Algebra.ofId (RatFunc k) (ArtinSchreierMonomial.FunctionField k p m))
    (AdjoinRoot.root (ArtinSchreierMonomial.equationPolynomial k p m))
    (by
      rw [equationPolynomial_X_pow k p m]
      exact AdjoinRoot.eval₂_root (ArtinSchreierMonomial.equationPolynomial k p m)) r

@[simp, grind =]
theorem monomialAlgEquiv_genX (k : Type*) [Field k] (p m : ℕ) :
    monomialAlgEquiv k p m (ArtinSchreierMonomial.genX k p m) = genX k p (X ^ m) := by
  rw [ArtinSchreierMonomial.genX_def, genX_def, monomialAlgEquiv_algebraMap_ratFunc]

@[simp, grind =]
theorem monomialAlgEquiv_genY (k : Type*) [Field k] (p m : ℕ) :
    monomialAlgEquiv k p m (ArtinSchreierMonomial.genY k p m) = genY k p (X ^ m) := by
  rw [ArtinSchreierMonomial.genY_def, genY_def]
  exact AdjoinRoot.liftAlgHom_root (ArtinSchreierMonomial.equationPolynomial k p m)
    (Algebra.ofId (RatFunc k) (FunctionField k p (X ^ m)))
    (AdjoinRoot.root (equationPolynomial k p ((X : k[X]) ^ m)))
    (by
      rw [← equationPolynomial_X_pow k p m]
      exact AdjoinRoot.eval₂_root (equationPolynomial k p ((X : k[X]) ^ m)))

@[simp, grind =]
theorem monomialAlgEquiv_symm_genX (k : Type*) [Field k] (p m : ℕ) :
    (monomialAlgEquiv k p m).symm (genX k p (X ^ m)) = ArtinSchreierMonomial.genX k p m := by
  rw [ArtinSchreierMonomial.genX_def, genX_def, monomialAlgEquiv_symm_algebraMap_ratFunc]

@[simp, grind =]
theorem monomialAlgEquiv_symm_genY (k : Type*) [Field k] (p m : ℕ) :
    (monomialAlgEquiv k p m).symm (genY k p (X ^ m)) = ArtinSchreierMonomial.genY k p m := by
  rw [ArtinSchreierMonomial.genY_def, genY_def]
  exact AdjoinRoot.liftAlgHom_root (equationPolynomial k p ((X : k[X]) ^ m))
    (Algebra.ofId (RatFunc k) (ArtinSchreierMonomial.FunctionField k p m))
    (AdjoinRoot.root (ArtinSchreierMonomial.equationPolynomial k p m))
    (by
      rw [equationPolynomial_X_pow k p m]
      exact AdjoinRoot.eval₂_root (ArtinSchreierMonomial.equationPolynomial k p m))

/-- Equality of `r`-th Cartier ranks between `ArtinSchreierPoly.FunctionField k p (X ^ m)` and
`ArtinSchreierMonomial.FunctionField k p m`. -/
@[simp]
theorem cartierRank_X_pow (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (m : ℕ) [Fact (¬ p ∣ m)] (r : ℕ) :
    cartierRank k (FunctionField k p (X ^ m)) p r =
      cartierRank k (ArtinSchreierMonomial.FunctionField k p m) p r :=
  cartierRank_eq_of_ringEquiv (RingEquiv.refl k) (monomialAlgEquiv k p m).toRingEquiv
    (monomialAlgEquiv k p m).commutes p r

/-- Equality of `r`-th Cartier kernel dimensions between
`ArtinSchreierPoly.FunctionField k p (X ^ m)` and `ArtinSchreierMonomial.FunctionField k p m`. -/
@[simp]
theorem cartierKerDim_X_pow (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (m : ℕ) [Fact (¬ p ∣ m)] (r : ℕ) :
    cartierKerDim k (FunctionField k p (X ^ m)) p r =
      cartierKerDim k (ArtinSchreierMonomial.FunctionField k p m) p r :=
  cartierKerDim_eq_of_ringEquiv (RingEquiv.refl k) (monomialAlgEquiv k p m).toRingEquiv
    (monomialAlgEquiv k p m).commutes p r

/-- Equality of genera between `ArtinSchreierPoly.FunctionField k p f` and
`ArtinSchreierMonomial.FunctionField k p f.natDegree`. -/
theorem genus_eq_monomial (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : k[X]) [Fact (¬ p ∣ f.natDegree)] :
    genus k (FunctionField k p f) =
      genus k (ArtinSchreierMonomial.FunctionField k p f.natDegree) := by
  have h1 := two_mul_genus k p f
  have h2 := ArtinSchreierMonomial.two_mul_genus k p f.natDegree
  omega

end MonomialComparison

/-! ### 2. General Cartier expansion and Cartier–Manin matrix (`r = 1`) -/

section CartierExpansion

private theorem pow_eq_sum_of_pow_sub_self_eq {R : Type*} [CommRing R] {p : ℕ} {y fx : R}
    (hy : y ^ p - y = fx) (j : ℕ) :
    y ^ j = ∑ τ ∈ Finset.range (j + 1), (-1 : R) ^ (j - τ) * (j.choose τ : R) *
      (y ^ τ) ^ p * fx ^ (j - τ) := by
  have hy' : y = y ^ p + (-fx) := by linear_combination -hy
  conv_lhs => rw [hy']
  rw [add_pow]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← pow_mul, mul_comm p τ, pow_mul, neg_eq_neg_one_mul fx, mul_pow]
  ring

/-- **Artin–Schreier binomial identity**: in `FunctionField k p f` (`y ^ p - y = f(x)`),
`y ^ j = ∑_{τ = 0}^{j} (-1)^{j - τ} (j.choose τ) (y ^ τ) ^ p f(x)^{j - τ}`. -/
theorem genY_pow (k : Type*) [Field k] (p : ℕ) (f : k[X]) (j : ℕ) :
    (genY k p f) ^ j =
      ∑ τ ∈ Finset.range (j + 1), (-1 : FunctionField k p f) ^ (j - τ) *
        (j.choose τ : FunctionField k p f) * ((genY k p f) ^ τ) ^ p *
        (Polynomial.aeval (genX k p f) f) ^ (j - τ) :=
  pow_eq_sum_of_pow_sub_self_eq (genY_pow_sub_genY_eq_aeval k p f) j

private theorem genX_pow_mul_genY_pow_eq_sum_range (k : Type*) [Field k] (p : ℕ) (f : k[X])
    (i j : ℕ) :
    (genX k p f) ^ i * (genY k p f) ^ j =
      ∑ τ ∈ Finset.range (j + 1),
        ∑ μ ∈ Finset.range ((f ^ (j - τ)).natDegree + 1),
          algebraMap k (FunctionField k p f)
            ((-1 : k) ^ (j - τ) * (j.choose τ : k) * (f ^ (j - τ)).coeff μ) *
            (((genY k p f) ^ τ) ^ p * (genX k p f) ^ (i + μ)) := by
  rw [genY_pow k p f j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  set g : k[X] := f ^ (j - τ)
  have hgx : (genX k p f) ^ i * (Polynomial.aeval (genX k p f) f) ^ (j - τ) =
      ∑ μ ∈ Finset.range (g.natDegree + 1),
        algebraMap k (FunctionField k p f) (g.coeff μ) * (genX k p f) ^ (i + μ) := by
    have haev : (Polynomial.aeval (genX k p f) f) ^ (j - τ) =
        Polynomial.aeval (genX k p f) g := (map_pow _ f (j - τ)).symm
    rw [haev]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    rw [← mul_assoc, mul_comm ((genX k p f) ^ i), mul_assoc, ← pow_add]
  have hrearr : (genX k p f) ^ i *
      ((-1 : FunctionField k p f) ^ (j - τ) * (j.choose τ : FunctionField k p f) *
        ((genY k p f) ^ τ) ^ p * (Polynomial.aeval (genX k p f) f) ^ (j - τ)) =
      ((-1 : FunctionField k p f) ^ (j - τ) * (j.choose τ : FunctionField k p f) *
        ((genY k p f) ^ τ) ^ p) *
        ((genX k p f) ^ i * (Polynomial.aeval (genX k p f) f) ^ (j - τ)) := by ring
  rw [hrearr, hgx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

private theorem surviving_exp_mem_holomorphicExpFinset {p : ℕ} (hp : 2 ≤ p) {k : Type*} [Field k]
    {f : k[X]} {ij : ℕ × ℕ} (hij : ij ∈ holomorphicExpFinset p f.natDegree)
    {τ : ℕ} (hτ : τ ≤ ij.2) {μ : ℕ} (hμ_le : μ ≤ (f ^ (ij.2 - τ)).natDegree)
    (hmod : (ij.1 + μ) % p = p - 1) :
    ((ij.1 + μ + 1) / p - 1, τ) ∈ holomorphicExpFinset p f.natDegree := by
  obtain ⟨hj_lt, hineq⟩ := (mem_holomorphicExpFinset_iff hp).mp hij
  rw [mem_holomorphicExpFinset_iff hp]
  refine ⟨by omega, ?_⟩
  have hμ_deg : μ ≤ (ij.2 - τ) * f.natDegree := hμ_le.trans natDegree_pow_le
  have hdiv : p * ((ij.1 + μ + 1) / p - 1) + p = ij.1 + μ + 1 := by
    have hdm := Nat.div_add_mod (ij.1 + μ) p
    have hmu1 : ij.1 + μ + 1 = p * ((ij.1 + μ) / p + 1) := by rw [mul_add, mul_one]; omega
    rw [hmu1, Nat.mul_div_right _ (by omega), Nat.add_sub_cancel]
    ring
  have hsub_mul : (ij.2 - τ) * f.natDegree + f.natDegree * τ = f.natDegree * ij.2 := by
    rw [mul_comm (ij.2 - τ), ← mul_add, Nat.sub_add_cancel hτ]
  have hi_le : ij.1 ≤ p * ij.1 := Nat.le_mul_of_pos_left ij.1 (by omega)
  nlinarith

private theorem weilCartier_term_poly (k : Type*) [Field k] [PerfectField k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (f : k[X]) [Fact (¬ p ∣ f.natDegree)]
    (c : k) (τ m : ℕ) :
    weilCartier p (weilDifferentialSpaceMul (isFunctionField k p f)
        (algebraMap k (FunctionField k p f) c *
          (((genY k p f) ^ τ) ^ p * (genX k p f) ^ m))
        (weilDifferentialOfSeparating (isFunctionField k p f) (transcendental_genX k p f))) =
      if m % p = p - 1 then
        (frobeniusEquiv k p).symm c • monomialWeilDiff k p f ((m + 1) / p - 1, τ)
      else 0 := by
  have hF := isFunctionField k p f
  have hx := transcendental_genX k p f
  rw [map_mul, (weilDifferentialSpaceMul hF).commutes, mul_apply_eq_comp,
    Module.algebraMap_end_apply, map_smulₛₗ, map_mul, mul_apply_eq_comp,
    weilCartier_weilDifferentialSpaceMul_pow hF p ((genY k p f) ^ τ),
    weilCartier_pow_nat_weilDifferentialOfSeparating hF p hx m]
  split_ifs with hmod
  · rw [← mul_apply_eq_comp, ← map_mul, mul_comm ((genY k p f) ^ τ)]
    congr 1
    apply Subtype.ext
    rw [monomialWeilDiff_def, coe_weilDifferentialSpaceMul_apply]
  · rw [map_zero, smul_zero]

/-- **Cartier expansion on Weil differentials** for `y ^ p - y = f(x)`: `weilCartier p` expands
`x ^ ij.1 y ^ ij.2 dx` over `0 ≤ τ ≤ ij.2` and `μ` with `(ij.1 + μ) % p = p - 1`. -/
theorem weilCartier_monomialWeilDiff (k : Type*) [Field k] [PerfectField k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (f : k[X]) [Fact (¬ p ∣ f.natDegree)] (ij : ℕ × ℕ) :
    weilCartier p (monomialWeilDiff k p f ij) =
      ∑ τ ∈ Finset.range (ij.2 + 1),
        ∑ μ ∈ (Finset.range ((f ^ (ij.2 - τ)).natDegree + 1)).filter
            (fun μ ↦ (ij.1 + μ) % p = p - 1),
          (frobeniusEquiv k p).symm
            ((-1 : k) ^ (ij.2 - τ) * (ij.2.choose τ : k) * (f ^ (ij.2 - τ)).coeff μ) •
            monomialWeilDiff k p f ((ij.1 + μ + 1) / p - 1, τ) := by
  have hmd : monomialWeilDiff k p f ij =
      weilDifferentialSpaceMul (isFunctionField k p f)
        ((genX k p f) ^ ij.1 * (genY k p f) ^ ij.2)
        (weilDifferentialOfSeparating (isFunctionField k p f) (transcendental_genX k p f)) :=
    Subtype.ext <| (monomialWeilDiff_def k p f ij).trans
      (coe_weilDifferentialSpaceMul_apply (isFunctionField k p f) _ _).symm
  rw [hmd, genX_pow_mul_genY_pow_eq_sum_range k p f ij.1 ij.2,
    map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [weilCartier_term_poly]

/-- **Coordinate formula for `regularCartier` in `holomorphicMonomialBasis`** on
`y ^ p - y = f(x)`. -/
theorem repr_regularCartier_holomorphicMonomialBasis (k : Type*) [Field k] [PerfectField k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (f : k[X]) [Fact (¬ p ∣ f.natDegree)]
    (uτ ij : holomorphicExpFinset p f.natDegree) :
    (holomorphicMonomialBasis k p f).repr
        (regularCartier p (holomorphicMonomialBasis k p f ij)) uτ =
      if uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 + 1 ≤ p * (uτ.1.1 + 1) then
        (frobeniusEquiv k p).symm
          ((-1 : k) ^ (ij.1.2 - uτ.1.2) * (ij.1.2.choose uτ.1.2 : k) *
            (f ^ (ij.1.2 - uτ.1.2)).coeff (p * (uτ.1.1 + 1) - 1 - ij.1.1))
      else 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set b := holomorphicMonomialBasis k p f
  let rangeFilt (τ : ℕ) : Finset ℕ :=
    (Finset.range ((f ^ (ij.1.2 - τ)).natDegree + 1)).filter (fun μ ↦ (ij.1.1 + μ) % p = p - 1)
  have hC_apply : regularCartier p (b ij) =
      ∑ τ ∈ (Finset.range (ij.1.2 + 1)).attach,
        ∑ μ ∈ (rangeFilt τ.1).attach,
          (frobeniusEquiv k p).symm
            ((-1 : k) ^ (ij.1.2 - τ.1) * (ij.1.2.choose τ.1 : k) *
              (f ^ (ij.1.2 - τ.1)).coeff μ.1) •
            b ⟨((ij.1.1 + μ.1 + 1) / p - 1, τ.1),
              surviving_exp_mem_holomorphicExpFinset hp2 ij.2
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp τ.2))
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp μ.2).1))
                (Finset.mem_filter.mp μ.2).2⟩ := by
    apply Subtype.ext
    have hcoe_reg : ((regularCartier p (b ij) :
        ↥(weilDifferentialFiltration (0 : Divisor k (FunctionField k p f)))) :
        Module.Dual k ↥(repartitionSpace k (FunctionField k p f))) =
        weilCartier p (monomialWeilDiff k p f ij.1) := by
      rw [← coe_weilCartier_of_mem_zero]
      exact congrArg Subtype.val (congrArg (weilCartier p)
        (Subtype.ext (coe_holomorphicMonomialBasis_apply k p f ij)))
    rw [hcoe_reg, weilCartier_monomialWeilDiff k p f ij.1,
      Submodule.coe_sum, Submodule.coe_sum,
      ← Finset.sum_attach (Finset.range (ij.1.2 + 1))]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Submodule.coe_sum, Submodule.coe_sum, ← Finset.sum_attach (rangeFilt τ.1)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [SetLike.val_smul, SetLike.val_smul, coe_holomorphicMonomialBasis_apply]
  classical
  rw [hC_apply, map_sum, Finset.sum_apply']
  simp_rw [map_sum, Finset.sum_apply', map_smul, Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Subtype.ext_iff, Prod.ext_iff]
  have hdiv_eq : ∀ {μ : ℕ}, (ij.1.1 + μ) % p = p - 1 →
      ((ij.1.1 + μ + 1) / p - 1 = uτ.1.1 ↔ ij.1.1 + μ + 1 = p * (uτ.1.1 + 1)) := fun {μ} hmod ↦ by
    have hdm := Nat.div_add_mod (ij.1.1 + μ) p
    have hmu1 : ij.1.1 + μ + 1 = p * ((ij.1.1 + μ) / p + 1) := by rw [mul_add, mul_one]; omega
    have hq : (ij.1.1 + μ + 1) / p - 1 = (ij.1.1 + μ) / p := by
      rw [hmu1, Nat.mul_div_right _ (by omega), Nat.add_sub_cancel]
    rw [hq]
    refine ⟨fun h ↦ by rw [h] at hmu1; exact hmu1, fun h ↦ ?_⟩
    have : p * ((ij.1.1 + μ) / p + 1) = p * (uτ.1.1 + 1) := hmu1.symm.trans h
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) this
    omega
  by_cases hτ_le : uτ.1.2 ≤ ij.1.2
  · have hτ_mem : uτ.1.2 ∈ Finset.range (ij.1.2 + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hτ_le)
    rw [Finset.sum_eq_single ⟨uτ.1.2, hτ_mem⟩]
    · by_cases hi_le : ij.1.1 + 1 ≤ p * (uτ.1.1 + 1)
      · rw [ite_eq_left ⟨hτ_le, hi_le⟩]
        set μ₀ : ℕ := p * (uτ.1.1 + 1) - 1 - ij.1.1
        have hsum_μ₀ : ij.1.1 + μ₀ + 1 = p * (uτ.1.1 + 1) := by omega
        have hmod_μ₀ : (ij.1.1 + μ₀) % p = p - 1 := by
          have : ij.1.1 + μ₀ = (p - 1) + p * uτ.1.1 := by
            have : p * (uτ.1.1 + 1) = p * uτ.1.1 + p := by ring
            omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        by_cases hμ₀_deg : μ₀ ≤ (f ^ (ij.1.2 - uτ.1.2)).natDegree
        · have hμ₀_mem : μ₀ ∈ rangeFilt uτ.1.2 := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hμ₀_deg), hmod_μ₀⟩
          rw [Finset.sum_eq_single ⟨μ₀, hμ₀_mem⟩]
          · simp [(hdiv_eq hmod_μ₀).mpr hsum_μ₀]
          · intro μ _ hne
            have hne_val : μ.1 ≠ μ₀ := fun h ↦ hne (Subtype.ext h)
            have hmod := (Finset.mem_filter.mp μ.2).2
            simp [show (ij.1.1 + μ.1 + 1) / p - 1 ≠ uτ.1.1 from fun h ↦
              hne_val (by have := (hdiv_eq hmod).mp h; omega)]
          · intro hnot; exact (hnot (Finset.mem_attach _ ⟨μ₀, hμ₀_mem⟩)).elim
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hμ₀_deg),
            mul_zero, map_zero]
          refine Finset.sum_eq_zero fun μ _ ↦ ?_
          have hdeg_μ : μ.1 ≤ (f ^ (ij.1.2 - uτ.1.2)).natDegree :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp μ.2).1)
          have hmod := (Finset.mem_filter.mp μ.2).2
          simp [show (ij.1.1 + μ.1 + 1) / p - 1 ≠ uτ.1.1 from fun h ↦ by
            have := (hdiv_eq hmod).mp h; omega]
      · rw [ite_eq_right (fun h ↦ hi_le h.2)]
        refine Finset.sum_eq_zero fun μ _ ↦ ?_
        have hmod := (Finset.mem_filter.mp μ.2).2
        simp [show (ij.1.1 + μ.1 + 1) / p - 1 ≠ uτ.1.1 from fun h ↦ by
          have := (hdiv_eq hmod).mp h; omega]
    · intro τ _ hne
      exact Finset.sum_eq_zero fun μ _ ↦ by
        simp [show τ.1 ≠ uτ.1.2 from fun h ↦ hne (Subtype.ext h)]
    · intro hnot; exact (hnot (Finset.mem_attach _ ⟨uτ.1.2, hτ_mem⟩)).elim
  · rw [ite_eq_right (fun h ↦ hτ_le h.1)]
    refine Finset.sum_eq_zero fun τ _ ↦ Finset.sum_eq_zero fun μ _ ↦ ?_
    have := Finset.mem_range.mp τ.2
    simp [show τ.1 ≠ uτ.1.2 by omega]

/-- **Explicit Cartier–Manin matrix formula** for `y ^ p - y = f(x)` in `holomorphicMonomialBasis`:
for `uτ, ij : holomorphicExpFinset p f.natDegree`, the `(uτ, ij)` entry of `M(C)` equals
`((-1)^{j - τ} (j.choose τ) [X^{p(u + 1) - 1 - i}](f^{j - τ}))^{1/p}` when `τ ≤ j` and
`i + 1 ≤ p * (u + 1)`, and `0` otherwise. -/
theorem cartierMatrix_holomorphicMonomialBasis_one_apply
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : k[X]) [Fact (¬ p ∣ f.natDegree)]
    (uτ ij : holomorphicExpFinset p f.natDegree) :
    cartierMatrix (holomorphicMonomialBasis k p f) p 1 uτ ij =
      if uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 + 1 ≤ p * (uτ.1.1 + 1) then
        (frobeniusEquiv k p).symm
          ((-1 : k) ^ (ij.1.2 - uτ.1.2) * (ij.1.2.choose uτ.1.2 : k) *
            (f ^ (ij.1.2 - uτ.1.2)).coeff (p * (uτ.1.1 + 1) - 1 - ij.1.1))
      else 0 := by
  rw [cartierMatrix_def, regularCartierIterate_one_apply,
    repr_regularCartier_holomorphicMonomialBasis]

end CartierExpansion

/-! ### 3. Unconditional first-iterate bound (`r = 1`) and small-height base cases -/

section FirstIterateAndBaseCases

local instance instFactNotDvdAddOne (p : ℕ) [Fact p.Prime] : Fact (¬ p ∣ (p + 1)) :=
  ⟨not_dvd_add_one p⟩

private theorem choose_ne_zero_of_lt_charP {k : Type*} [Semiring k] {p : ℕ} [Fact p.Prime]
    [CharP k p] {s t : ℕ} (hts : t ≤ s) (hsp : s < p) : (s.choose t : k) ≠ 0 := fun hzero ↦ by
  have hdvd : p ∣ s.choose t := (CharP.cast_eq_zero_iff k p (s.choose t)).mp hzero
  have hcop : p.Coprime (s.choose t) := (Fact.out : p.Prime).coprime_choose_of_lt hsp hts
  have h1 := Nat.dvd_gcd (dvd_refl p) hdvd
  rw [hcop.gcd_eq_one] at h1
  exact (Fact.out : p.Prime).not_dvd_one h1

/-- Pole-order weight `p * (u + 1) + τ * d` of a differential `x ^ u y ^ τ dx` on an Artin–Schreier
curve of degree `d`. -/
@[expose] def poleWeight (p d : ℕ) (ab : ℕ × ℕ) : ℕ :=
  p * (ab.1 + 1) + ab.2 * d

/-- Definitional unfolding of `poleWeight`. -/
theorem poleWeight_def (p d : ℕ) (ab : ℕ × ℕ) :
    poleWeight p d ab = p * (ab.1 + 1) + ab.2 * d := rfl

private theorem false_of_poleWeight_eq_of_lt {p d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d)
    {a b : ℕ × ℕ} (ha : a ∈ holomorphicExpFinset p d) (hb : b ∈ holomorphicExpFinset p d)
    (hlt : a.2 < b.2) (hw : poleWeight p d a = poleWeight p d b) : False := by
  have ha_lt := ((mem_holomorphicExpFinset_iff hp.two_le).mp ha).1
  have hb_lt := ((mem_holomorphicExpFinset_iff hp.two_le).mp hb).1
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hd (hd0 ▸ dvd_zero p)
  rw [poleWeight_def, poleWeight_def] at hw
  have hmul_lt : a.2 * d < b.2 * d := Nat.mul_lt_mul_of_pos_right hlt hd_pos
  have hbi : b.1 < a.1 := by
    have : p * (b.1 + 1) < p * (a.1 + 1) := by omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  have hdvd : p ∣ (b.2 - a.2) * d := by
    refine ⟨a.1 - b.1, ?_⟩
    zify [(by omega : a.2 ≤ b.2), (by omega : b.1 ≤ a.1)]
    linarith [show (p * (a.1 + 1) + a.2 * d : ℤ) = p * (b.1 + 1) + b.2 * d by exact_mod_cast hw]
  rcases hp.dvd_mul.mp hdvd with hpj | hpd
  · have := Nat.le_of_dvd (by omega) hpj
    omega
  · exact hd hpd

/-- When `p` is prime and `p ∤ d`, `poleWeight p d` is injective on `holomorphicExpFinset p d`. -/
theorem injective_poleWeight {p d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) :
    Set.InjOn (poleWeight p d) (holomorphicExpFinset p d : Set (ℕ × ℕ)) := by
  intro a ha b hb hw
  rcases lt_trichotomy a.2 b.2 with hlt | hj | hgt
  · exact (false_of_poleWeight_eq_of_lt hp hd ha hb hlt hw).elim
  · rw [poleWeight_def, poleWeight_def, hj] at hw
    have hmul : p * (a.1 + 1) = p * (b.1 + 1) := by omega
    have hi1 := Nat.eq_of_mul_eq_mul_left hp.pos hmul
    exact Prod.ext (by omega) hj
  · exact (false_of_poleWeight_eq_of_lt hp hd hb ha hgt hw.symm).elim

/-- Target exponent pairs `uτ ∈ holomorphicExpFinset p d` occurring in the image of `regularCartier`
on the monomial Artin–Schreier curve `y ^ p - y = x ^ d`. -/
@[expose] def monomialCartierImageFinset (p d : ℕ) : Finset (ℕ × ℕ) :=
  (holomorphicExpFinset p d).filter fun uτ ↦
    ∃ ij ∈ holomorphicExpFinset p d, uτ.2 ≤ ij.2 ∧ poleWeight p d uτ = ij.1 + 1 + ij.2 * d

/-- Definitional unfolding of `monomialCartierImageFinset`. -/
theorem monomialCartierImageFinset_def (p d : ℕ) :
    monomialCartierImageFinset p d =
      (holomorphicExpFinset p d).filter fun uτ ↦
        ∃ ij ∈ holomorphicExpFinset p d,
          uτ.2 ≤ ij.2 ∧ poleWeight p d uτ = ij.1 + 1 + ij.2 * d := rfl

@[grind =]
theorem mem_monomialCartierImageFinset_iff {p d : ℕ} {uτ : ℕ × ℕ} :
    uτ ∈ monomialCartierImageFinset p d ↔
      uτ ∈ holomorphicExpFinset p d ∧
        ∃ ij ∈ holomorphicExpFinset p d, uτ.2 ≤ ij.2 ∧ poleWeight p d uτ = ij.1 + 1 + ij.2 * d :=
  Finset.mem_filter

private theorem cartierRank_one_le_card_of_eq_X_pow
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (g : k[X]) [Fact (¬ p ∣ g.natDegree)] {m : ℕ} (hg : g = (X : k[X]) ^ m) :
    cartierRank k (FunctionField k p g) p 1 ≤ (monomialCartierImageFinset p m).card := by
  classical
  have hg_deg : g.natDegree = m := by rw [hg, natDegree_X_pow]
  set b := holomorphicMonomialBasis k p g
  rw [← rank_cartierMatrix b p 1]
  let T : Finset (holomorphicExpFinset p g.natDegree) :=
    Finset.univ.filter fun uτ ↦ uτ.1 ∈ monomialCartierImageFinset p m
  have hzero_outside : ∀ (uτ ij : holomorphicExpFinset p g.natDegree),
      uτ ∉ T → cartierMatrix b p 1 uτ ij = 0 := by
    intro uτ ij hnot
    by_contra hne
    apply hnot
    rw [cartierMatrix_holomorphicMonomialBasis_one_apply] at hne
    by_cases hcond : uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 + 1 ≤ p * (uτ.1.1 + 1)
    · rw [ite_eq_left hcond] at hne
      obtain ⟨hτ_le, hi_le⟩ := hcond
      have hcoeff_ne :
          (g ^ (ij.1.2 - uτ.1.2)).coeff (p * (uτ.1.1 + 1) - 1 - ij.1.1) ≠ 0 := by
        intro hc0
        rw [hc0, mul_zero, map_zero] at hne
        exact hne rfl
      have hpow_eq : ∀ n : ℕ, g ^ n = X ^ (n * m) := fun n ↦ by
        rw [hg, ← pow_mul, mul_comm]
      rw [hpow_eq (ij.1.2 - uτ.1.2), Polynomial.coeff_X_pow] at hcoeff_ne
      by_cases hexp : p * (uτ.1.1 + 1) - 1 - ij.1.1 = (ij.1.2 - uτ.1.2) * m
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_monomialCartierImageFinset_iff.mpr ?_⟩
        have huτ_mem : uτ.1 ∈ holomorphicExpFinset p m := by rw [← hg_deg]; exact uτ.2
        have hij_mem : ij.1 ∈ holomorphicExpFinset p m := by rw [← hg_deg]; exact ij.2
        refine ⟨huτ_mem, ij.1, hij_mem, hτ_le, ?_⟩
        rw [poleWeight_def]
        have hmul_sub : (ij.1.2 - uτ.1.2) * m + uτ.1.2 * m = ij.1.2 * m := by
          rw [← add_mul, Nat.sub_add_cancel hτ_le]
        omega
      · rw [ite_eq_right hexp] at hcoeff_ne
        exact absurd rfl hcoeff_ne
    · rw [ite_eq_right hcond] at hne
      exact absurd rfl hne
  let embedT : (T → k) →ₗ[k] (holomorphicExpFinset p g.natDegree → k) :=
    LinearMap.pi fun uτ ↦ if huτ : uτ ∈ T then LinearMap.proj ⟨uτ, huτ⟩ else 0
  have hrange_le : LinearMap.range (cartierMatrix b p 1).mulVecLin ≤ LinearMap.range embedT := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun x ↦ (cartierMatrix b p 1).mulVecLin v x.1, ?_⟩
    ext uτ
    simp only [embedT, LinearMap.pi_apply]
    by_cases huτ : uτ ∈ T
    · simp [huτ]
    · simp only [huτ, ↓reduceDIte, LinearMap.zero_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct]
      exact (Finset.sum_eq_zero fun ij _ ↦ by
        change cartierMatrix b p 1 uτ ij * v ij = 0
        rw [hzero_outside uτ ij huτ, zero_mul]).symm
  have hcard_T : T.card ≤ (monomialCartierImageFinset p m).card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun uτ huτ ↦ (Finset.mem_filter.mp huτ).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  calc (cartierMatrix b p 1).rank
      = Module.finrank k (LinearMap.range (cartierMatrix b p 1).mulVecLin) := rfl
    _ ≤ Module.finrank k (LinearMap.range embedT) := Submodule.finrank_mono hrange_le
    _ ≤ Module.finrank k (T → k) := LinearMap.finrank_range_le embedT
    _ = Fintype.card T := Module.finrank_pi k
    _ = T.card := Fintype.card_coe T
    _ ≤ (monomialCartierImageFinset p m).card := hcard_T

/-- On the monomial curve `y ^ p - y = x ^ m`, `rk(C) ≤ #(monomialCartierImageFinset p m)`. -/
theorem cartierRank_one_le_card_monomialCartierImageFinset
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (m : ℕ) [Fact (¬ p ∣ m)] :
    cartierRank k (ArtinSchreierMonomial.FunctionField k p m) p 1 ≤
      (monomialCartierImageFinset p m).card := by
  let _ : Fact (¬ p ∣ ((X : k[X]) ^ m).natDegree) := ⟨not_dvd_natDegree_X_pow k p m⟩
  rw [← cartierRank_X_pow k p m 1]
  exact cartierRank_one_le_card_of_eq_X_pow k p ((X : k[X]) ^ m) rfl

/-- For every `f : k[X]` with `p ∤ deg f`, pole-weight triangularity of `regularCartier` gives
`#(monomialCartierImageFinset p f.natDegree) ≤ rk(C_f)`. -/
theorem card_monomialCartierImageFinset_le_cartierRank_one
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : k[X]) [Fact (¬ p ∣ f.natDegree)] :
    (monomialCartierImageFinset p f.natDegree).card ≤
      cartierRank k (FunctionField k p f) p 1 := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hd_not_dvd : ¬ p ∣ f.natDegree := Fact.out
  have hf_ne : f ≠ 0 := ne_zero_of_not_dvd hd_not_dvd
  set d := f.natDegree
  set b := holomorphicMonomialBasis k p f
  rw [← rank_cartierMatrix b p 1]
  set S := monomialCartierImageFinset p d
  let uτOf (x : S) : holomorphicExpFinset p d :=
    ⟨x.1, (mem_monomialCartierImageFinset_iff.mp x.2).1⟩
  have hexists_src : ∀ x : S, ∃ ij : holomorphicExpFinset p d,
      (uτOf x).1.2 ≤ ij.1.2 ∧ poleWeight p d (uτOf x).1 = ij.1.1 + 1 + ij.1.2 * d := fun x ↦ by
    obtain ⟨_, ij, hij, hle, hwt⟩ := mem_monomialCartierImageFinset_iff.mp x.2
    exact ⟨⟨ij, hij⟩, hle, hwt⟩
  choose srcOf hsrc_le hsrc_wt using hexists_src
  let w : S → (holomorphicExpFinset p d → k) :=
    fun x uτ ↦ cartierMatrix b p 1 uτ (srcOf x)
  have hdiag_ne : ∀ x : S, w x (uτOf x) ≠ 0 := fun x ↦ by
    dsimp only [w]
    rw [cartierMatrix_holomorphicMonomialBasis_one_apply]
    have hwt := hsrc_wt x
    rw [poleWeight_def] at hwt
    have hle := hsrc_le x
    set n := (srcOf x).1.2 - (uτOf x).1.2
    have hn_mul : n * d + (uτOf x).1.2 * d = (srcOf x).1.2 * d := by
      rw [← add_mul, Nat.sub_add_cancel hle]
    have hi_le : (srcOf x).1.1 + 1 ≤ p * ((uτOf x).1.1 + 1) := by omega
    have hexp_eq : p * ((uτOf x).1.1 + 1) - 1 - (srcOf x).1.1 = (f ^ n).natDegree := by
      rw [natDegree_pow]
      change p * ((uτOf x).1.1 + 1) - 1 - (srcOf x).1.1 = n * d
      omega
    rw [ite_eq_left ⟨hle, hi_le⟩, hexp_eq, ← Polynomial.leadingCoeff, leadingCoeff_pow]
    have hj_lt : (srcOf x).1.2 < p := by
      have := ((mem_holomorphicExpFinset_iff hp2).mp (srcOf x).2).1
      omega
    refine (map_ne_zero (frobeniusEquiv k p).symm).mpr ?_
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (choose_ne_zero_of_lt_charP hle hj_lt))
      (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hf_ne))
  have htri : ∀ (x : S) (uτ' : holomorphicExpFinset p d),
      poleWeight p d (uτOf x).1 < poleWeight p d uτ'.1 → w x uτ' = 0 := by
    intro x uτ' hlt
    dsimp only [w]
    rw [cartierMatrix_holomorphicMonomialBasis_one_apply]
    split_ifs with hcond
    · obtain ⟨hτ_le, hi_le⟩ := hcond
      have hcoeff0 : (f ^ ((srcOf x).1.2 - uτ'.1.2)).coeff
          (p * (uτ'.1.1 + 1) - 1 - (srcOf x).1.1) = 0 := by
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        rw [natDegree_pow]
        change ((srcOf x).1.2 - uτ'.1.2) * d < p * (uτ'.1.1 + 1) - 1 - (srcOf x).1.1
        have hwt := hsrc_wt x
        rw [poleWeight_def] at hwt
        rw [poleWeight_def, poleWeight_def] at hlt
        have hn_mul : ((srcOf x).1.2 - uτ'.1.2) * d + uτ'.1.2 * d = (srcOf x).1.2 * d := by
          rw [← add_mul, Nat.sub_add_cancel hτ_le]
        omega
      rw [hcoeff0, mul_zero, map_zero]
    · rfl
  have hw_li : LinearIndependent k w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hnot
    obtain ⟨x₀, hx₀⟩ := hnot
    let supp : Finset S := Finset.univ.filter fun x ↦ c x ≠ 0
    have hsupp_ne : supp.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
    obtain ⟨xmax, hxmax_mem, hxmax_le⟩ :=
      supp.exists_max_image (fun x : S ↦ poleWeight p d (uτOf x).1) hsupp_ne
    have hcoord : (∑ x : S, c x • w x) (uτOf xmax) = 0 := by rw [hc]; rfl
    rw [Finset.sum_apply, Finset.sum_eq_single xmax] at hcoord
    · rw [Pi.smul_apply, smul_eq_mul] at hcoord
      exact (Finset.mem_filter.mp hxmax_mem).2 ((mul_eq_zero.mp hcoord).resolve_right
        (hdiag_ne xmax))
    · intro x _ hne
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hcx : c x = 0
      · rw [hcx, zero_mul]
      · have hx_mem : x ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩
        have hle_wt : poleWeight p d (uτOf x).1 ≤ poleWeight p d (uτOf xmax).1 :=
          hxmax_le x hx_mem
        have hne_wt : poleWeight p d (uτOf x).1 ≠ poleWeight p d (uτOf xmax).1 := fun heq ↦
          hne <| Subtype.ext <| injective_poleWeight hp_prime hd_not_dvd
            (uτOf x).2 (uτOf xmax).2 heq
        rw [htri x (uτOf xmax) (lt_of_le_of_ne hle_wt hne_wt), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ xmax)).elim
  let wRange : S → LinearMap.range (cartierMatrix b p 1).mulVecLin := fun x ↦
    ⟨w x, Pi.single (srcOf x) 1, by
      ext uτ
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (srcOf x)]
      · rw [Pi.single_eq_same, mul_one]
      · intro ij _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim⟩
  have hwRange_li : LinearIndependent k wRange :=
    LinearIndependent.of_comp (LinearMap.range _).subtype hw_li
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Module.finrank k (LinearMap.range (cartierMatrix b p 1).mulVecLin) :=
      hwRange_li.fintype_card_le_finrank
    _ = (cartierMatrix b p 1).rank := rfl

/-- Exact combinatorial formula for the first-iterate Cartier rank of the monomial curve
`y ^ p - y = x ^ m`: `rk(C_{x ^ m}) = #(monomialCartierImageFinset p m)`. -/
theorem cartierRank_monomial_one_eq_card
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (m : ℕ) [Fact (¬ p ∣ m)] :
    cartierRank k (ArtinSchreierMonomial.FunctionField k p m) p 1 =
      (monomialCartierImageFinset p m).card := by
  refine le_antisymm (cartierRank_one_le_card_monomialCartierImageFinset k p m) ?_
  let _ : Fact (¬ p ∣ ((X : k[X]) ^ m).natDegree) := ⟨not_dvd_natDegree_X_pow k p m⟩
  rw [← cartierRank_X_pow k p m 1]
  have h := card_monomialCartierImageFinset_le_cartierRank_one k p ((X : k[X]) ^ m)
  rwa [natDegree_X_pow] at h

/-- **Unconditional first-iterate Cartier-rank lower bound** (Booher–Cais / Elkin / Groen, `r = 1`):
for every prime `p`, perfect field `k` of characteristic `p`, and polynomial `f ∈ k[X]` with
`p ∤ deg f`, the first-iterate Cartier rank of `y ^ p - y = f(x)` is at least that of the monomial
curve `y ^ p - y = x ^ (deg f)`. -/
theorem cartierRank_one_ge_monomial
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : k[X]) [Fact (¬ p ∣ f.natDegree)] :
    cartierRank k (ArtinSchreierMonomial.FunctionField k p f.natDegree) p 1 ≤
      cartierRank k (FunctionField k p f) p 1 :=
  (cartierRank_one_le_card_monomialCartierImageFinset k p f.natDegree).trans
    (card_monomialCartierImageFinset_le_cartierRank_one k p f)

/-- **Unconditional first-iterate Cartier-kernel upper bound** (Booher–Cais / Elkin / Groen,
`r = 1`): for every prime `p`, perfect field `k` of characteristic `p`, and polynomial `f ∈ k[X]`
with `p ∤ deg f`, `dim_k ker(C_f) ≤ dim_k ker(C_{x ^ (deg f)})`. -/
theorem cartierKerDim_one_le_monomial
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : k[X]) [Fact (¬ p ∣ f.natDegree)] :
    cartierKerDim k (FunctionField k p f) p 1 ≤
      cartierKerDim k (ArtinSchreierMonomial.FunctionField k p f.natDegree) p 1 := by
  have hge := cartierRank_one_ge_monomial k p f
  have hadd_f := cartierRank_add_cartierKerDim (isFunctionField k p f)
    (isIntegrallyClosedIn k p f) p 1
  have hadd_m := cartierRank_add_cartierKerDim
    (ArtinSchreierMonomial.isFunctionField k p f.natDegree)
    (ArtinSchreierMonomial.isIntegrallyClosedIn k p f.natDegree) p 1
  have hg := genus_eq_monomial k p f
  omega

/-- Base case (under standard Lean axioms) `r ≤ 1` for Cartier ranks across arbitrary degrees `p ∤
  deg f`. -/
theorem cartierRank_ge_monomial_of_le_one
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : k[X]) [Fact (¬ p ∣ f.natDegree)] {r : ℕ} (hr : r ≤ 1) :
    cartierRank k (ArtinSchreierMonomial.FunctionField k p f.natDegree) p r ≤
      cartierRank k (FunctionField k p f) p r := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · rw [cartierRank_zero (ArtinSchreierMonomial.isFunctionField k p f.natDegree)
        (ArtinSchreierMonomial.isIntegrallyClosedIn k p f.natDegree) p,
      cartierRank_zero (isFunctionField k p f) (isIntegrallyClosedIn k p f) p,
      genus_eq_monomial k p f]
  · exact cartierRank_one_ge_monomial k p f

/-- Base case (under standard Lean axioms) `r ≤ 1` for Cartier kernel dimensions across arbitrary
  degrees
`p ∤ deg f`. -/
theorem cartierKerDim_le_monomial_of_le_one
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : k[X]) [Fact (¬ p ∣ f.natDegree)] {r : ℕ} (hr : r ≤ 1) :
    cartierKerDim k (FunctionField k p f) p r ≤
      cartierKerDim k (ArtinSchreierMonomial.FunctionField k p f.natDegree) p r := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · rw [cartierKerDim_zero, cartierKerDim_zero]
  · exact cartierKerDim_one_le_monomial k p f

private theorem monomialCartierImageFinset_two_eq_empty {p : ℕ} (hp : 2 ≤ p) :
    monomialCartierImageFinset p 2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro uτ huτ
  obtain ⟨_, ij, hij, _, hwt⟩ := mem_monomialCartierImageFinset_iff.mp huτ
  obtain ⟨_, hineq⟩ := (mem_holomorphicExpFinset_iff hp).mp hij
  rw [poleWeight_def] at hwt
  have hi0 : ij.1 = 0 := by
    by_contra hne
    have := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hne)
    omega
  rw [hi0] at hineq hwt
  have : p ≤ p * (uτ.1 + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos uτ.1)
  omega

private theorem monomialCartierImageFinset_add_one_eq_empty {p : ℕ} (hp : 2 ≤ p) :
    monomialCartierImageFinset p (p + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro uτ huτ
  obtain ⟨_, ij, hij, hτ_le, hwt⟩ := mem_monomialCartierImageFinset_iff.mp huτ
  obtain ⟨_, hineq⟩ := (mem_holomorphicExpFinset_iff hp).mp hij
  have hij_sum : ij.1 + ij.2 ≤ p - 2 := by
    by_contra hlt
    have hge : p - 1 ≤ ij.1 + ij.2 := by omega
    have hmul : p * (p - 1) ≤ p * (ij.1 + ij.2) := Nat.mul_le_mul_left p hge
    have hexp : p * ij.1 + (p + 1) * ij.2 = p * (ij.1 + ij.2) + ij.2 := by ring
    have hrhs : (p - 1) * (p + 1 - 1) = p * (p - 1) := by rw [Nat.add_sub_cancel, mul_comm]
    omega
  rw [poleWeight_def] at hwt
  set n := ij.2 - uτ.2
  have hn_mul : n * (p + 1) + uτ.2 * (p + 1) = ij.2 * (p + 1) := by
    rw [← add_mul, Nat.sub_add_cancel hτ_le]
  have heq : p * (uτ.1 + 1) = p * n + (ij.1 + n + 1) := by
    have : n * (p + 1) = p * n + n := by ring
    omega
  have hmod := congrArg (· % p) heq
  rw [Nat.mul_mod_right, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (show ij.1 + n + 1 < p by omega)] at hmod
  omega

/-- On `y ^ p - y = x ^ 2` (`p` odd prime), every positive Cartier rank `rk(C ^ r)` (`1 ≤ r`)
vanishes. -/
theorem cartierRank_monomial_two_eq_zero
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Fact (¬ p ∣ 2)] {r : ℕ} (hr : 1 ≤ r) :
    cartierRank k (ArtinSchreierMonomial.FunctionField k p 2) p r = 0 := by
  have hr1 : cartierRank k (ArtinSchreierMonomial.FunctionField k p 2) p 1 = 0 := by
    rw [cartierRank_monomial_one_eq_card,
      monomialCartierImageFinset_two_eq_empty (Fact.out : p.Prime).two_le, Finset.card_empty]
  have := cartierRank_antitone (ArtinSchreierMonomial.isFunctionField k p 2) p hr
  omega

/-- On the Hermitian curve `y ^ p - y = x ^ (p + 1)`, every positive Cartier rank `rk(C ^ r)`
(`1 ≤ r`) vanishes. -/
theorem cartierRank_monomial_add_one_eq_zero
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {r : ℕ} (hr : 1 ≤ r) :
    cartierRank k (ArtinSchreierMonomial.FunctionField k p (p + 1)) p r = 0 := by
  have hr1 : cartierRank k (ArtinSchreierMonomial.FunctionField k p (p + 1)) p 1 = 0 := by
    rw [cartierRank_monomial_one_eq_card,
      monomialCartierImageFinset_add_one_eq_empty (Fact.out : p.Prime).two_le, Finset.card_empty]
  have := cartierRank_antitone (ArtinSchreierMonomial.isFunctionField k p (p + 1)) p hr
  omega

/-- Standard Lean axioms height-`0` base case (`deg f = 2`, `p` odd prime): for every `r : ℕ`,
`dim_k ker(C_f ^ r) ≤ dim_k ker(C_{x ^ 2} ^ r)`. -/
theorem cartierKerDim_le_monomial_of_natDegree_eq_two
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Fact (¬ p ∣ 2)] (f : k[X]) [Fact (¬ p ∣ f.natDegree)]
    (hdeg : f.natDegree = 2) (r : ℕ) :
    cartierKerDim k (FunctionField k p f) p r ≤
      cartierKerDim k (ArtinSchreierMonomial.FunctionField k p 2) p r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [cartierKerDim_zero, cartierKerDim_zero]
  · have hadd_f := cartierRank_add_cartierKerDim (isFunctionField k p f)
      (isIntegrallyClosedIn k p f) p r
    have hadd_m := cartierRank_add_cartierKerDim (ArtinSchreierMonomial.isFunctionField k p 2)
      (ArtinSchreierMonomial.isIntegrallyClosedIn k p 2) p r
    rw [cartierRank_monomial_two_eq_zero k p (Nat.pos_of_ne_zero hr0), zero_add] at hadd_m
    have hg_f := two_mul_genus k p f
    have hg_m := ArtinSchreierMonomial.two_mul_genus k p 2
    rw [hdeg] at hg_f
    omega

/-- Standard Lean axioms height-`1` base case (`deg f = p + 1`): for every `r : ℕ`,
`dim_k ker(C_f ^ r) ≤ dim_k ker(C_{x ^ (p + 1)} ^ r)`. -/
theorem cartierKerDim_le_monomial_of_natDegree_eq_add_one
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : k[X]) [Fact (¬ p ∣ f.natDegree)]
    (hdeg : f.natDegree = p + 1) (r : ℕ) :
    cartierKerDim k (FunctionField k p f) p r ≤
      cartierKerDim k (ArtinSchreierMonomial.FunctionField k p (p + 1)) p r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [cartierKerDim_zero, cartierKerDim_zero]
  · have hadd_f := cartierRank_add_cartierKerDim (isFunctionField k p f)
      (isIntegrallyClosedIn k p f) p r
    have hadd_m := cartierRank_add_cartierKerDim
      (ArtinSchreierMonomial.isFunctionField k p (p + 1))
      (ArtinSchreierMonomial.isIntegrallyClosedIn k p (p + 1)) p r
    rw [cartierRank_monomial_add_one_eq_zero k p (Nat.pos_of_ne_zero hr0), zero_add] at hadd_m
    have hg_f := two_mul_genus k p f
    have hg_m := ArtinSchreierMonomial.two_mul_genus k p (p + 1)
    rw [hdeg] at hg_f
    omega

end FirstIterateAndBaseCases

/-! ### 4. Sharpness counterexample (under standard Lean axioms) (`p = 5`, `deg f = 8`, `r = 2`) -/

section Counterexample

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactNotDvdFiveEight : Fact (¬ 5 ∣ 8) := ⟨by decide⟩

/-- Explicit degree-`8` polynomial `4 X ^ 8 + 4 X ^ 7 + X ^ 6 + 4 X ^ 3 + 2 X ^ 2 + 3 X` over
`ZMod 5` whose Artin–Schreier curve has strictly smaller `C ^ 2`-rank (`1 < 2`) and strictly larger
`C ^ 2`-kernel dimension (`13 > 12`) than the monomial curve `y ^ 5 - y = x ^ 8`. -/
@[expose] def counterexamplePolyFiveEight : (ZMod 5)[X] :=
  4 * X ^ 8 + 4 * X ^ 7 + X ^ 6 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X

/-- Definitional unfolding of `counterexamplePolyFiveEight`. -/
theorem counterexamplePolyFiveEight_def :
    counterexamplePolyFiveEight =
      4 * X ^ 8 + 4 * X ^ 7 + X ^ 6 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X := rfl

/-- `counterexamplePolyFiveEight` has exact degree `8`. -/
@[simp, grind =]
theorem natDegree_counterexamplePolyFiveEight : counterexamplePolyFiveEight.natDegree = 8 := by
  rw [counterexamplePolyFiveEight_def]
  compute_degree!

/-- `5` does not divide `counterexamplePolyFiveEight.natDegree = 8`. -/
theorem not_dvd_natDegree_counterexamplePolyFiveEight :
    ¬ 5 ∣ counterexamplePolyFiveEight.natDegree := by
  rw [natDegree_counterexamplePolyFiveEight]
  decide

local instance instFactNotDvdCounterexamplePolyFiveEight :
    Fact (¬ 5 ∣ counterexamplePolyFiveEight.natDegree) :=
  ⟨not_dvd_natDegree_counterexamplePolyFiveEight⟩

/-- The degree `8` of `counterexamplePolyFiveEight` is not of the form `5 ^ h + 1` for any `h`. -/
theorem natDegree_counterexamplePolyFiveEight_ne_pow_add_one (h : ℕ) :
    counterexamplePolyFiveEight.natDegree ≠ 5 ^ h + 1 := by
  rw [natDegree_counterexamplePolyFiveEight]
  rcases h with _ | _ | h
  · decide
  · decide
  · have : 1 ≤ 5 ^ h := Nat.one_le_pow h 5 (by decide)
    simp only [pow_succ]
    omega

private def polyPowCoeff (c : ℕ → ZMod 5) (deg : ℕ) : ℕ → ℕ → ZMod 5
  | 0, m => if m = 0 then 1 else 0
  | n + 1, m =>
    ∑ k ∈ Finset.range (deg + 1), if k ≤ m then c k * polyPowCoeff c deg n (m - k) else 0

private theorem coeff_pow_eq_polyPowCoeff {f : (ZMod 5)[X]} {c : ℕ → ZMod 5} {deg : ℕ}
    (hdeg : f.natDegree ≤ deg) (hc : ∀ k, f.coeff k = c k) :
    ∀ n m : ℕ, (f ^ n).coeff m = polyPowCoeff c deg n m
  | 0, m => by simp [polyPowCoeff, Polynomial.coeff_one]
  | n + 1, m => by
    rw [pow_succ', Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      polyPowCoeff]
    by_cases hm : m ≤ deg
    · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [ite_eq_left hkm, hc k, coeff_pow_eq_polyPowCoeff hdeg hc n (m - k)]
      · intro k _ hk_not
        have hgt : m < k := Nat.lt_of_not_ge fun hle ↦ hk_not (Finset.mem_range.mpr (by omega))
        rw [ite_eq_right (by omega)]
    · rw [← Finset.sum_subset (Finset.range_mono (by omega : deg + 1 ≤ m + 1))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkd : k ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [ite_eq_left (by omega), hc k, coeff_pow_eq_polyPowCoeff hdeg hc n (m - k)]
      · intro k _ hk_not
        have hgt : deg < k := Nat.lt_of_not_ge fun hle ↦ hk_not (Finset.mem_range.mpr (by omega))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt), zero_mul]

private def computableCartierMat1 (c : ℕ → ZMod 5) :
    Matrix (holomorphicExpFinset 5 8) (holomorphicExpFinset 5 8) (ZMod 5) :=
  Matrix.of fun uτ ij ↦
    if uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 + 1 ≤ 5 * (uτ.1.1 + 1) then
      (-1 : ZMod 5) ^ (ij.1.2 - uτ.1.2) * (ij.1.2.choose uτ.1.2 : ZMod 5) *
        polyPowCoeff c 8 (ij.1.2 - uτ.1.2) (5 * (uτ.1.1 + 1) - 1 - ij.1.1)
    else 0

private theorem frobeniusEquiv_symm_zmod_five (x : ZMod 5) :
    (frobeniusEquiv (ZMod 5) 5).symm x = x := by
  apply (frobeniusEquiv (ZMod 5) 5).injective
  rw [RingEquiv.apply_symm_apply, frobeniusEquiv_def, ZMod.pow_card]

private theorem cartierMatrix_two_eq_sq_computable {f : (ZMod 5)[X]}
    [Fact (¬ 5 ∣ f.natDegree)] {c : ℕ → ZMod 5} (hdeg : f.natDegree = 8)
    (hc : ∀ k, f.coeff k = c k) :
    (cartierMatrix (holomorphicMonomialBasis (ZMod 5) 5 f) 5 2).rank =
      (computableCartierMat1 c * computableCartierMat1 c).rank := by
  set b := holomorphicMonomialBasis (ZMod 5) 5 f
  have hmap : (cartierMatrix b 5 1).map (frobeniusEquiv (ZMod 5) 5).symm = cartierMatrix b 5 1 := by
    ext i j
    simp [frobeniusEquiv_symm_zmod_five]
  let e : holomorphicExpFinset 5 8 ≃ holomorphicExpFinset 5 f.natDegree :=
    Equiv.subtypeEquivRight fun x ↦ by rw [hdeg]
  have hsub1 : (cartierMatrix b 5 1).submatrix e e = computableCartierMat1 c := by
    ext uτ ij
    rw [Matrix.submatrix_apply, cartierMatrix_holomorphicMonomialBasis_one_apply,
      frobeniusEquiv_symm_zmod_five, computableCartierMat1, Matrix.of_apply]
    by_cases hcond : uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 + 1 ≤ 5 * (uτ.1.1 + 1)
    · have hcond' : (e uτ).1.2 ≤ (e ij).1.2 ∧ (e ij).1.1 + 1 ≤ 5 * ((e uτ).1.1 + 1) := hcond
      rw [ite_eq_left hcond', ite_eq_left hcond]
      congr 1
      exact coeff_pow_eq_polyPowCoeff hdeg.le hc _ _
    · have hcond' : ¬ ((e uτ).1.2 ≤ (e ij).1.2 ∧ (e ij).1.1 + 1 ≤ 5 * ((e uτ).1.1 + 1)) := hcond
      rw [ite_eq_right hcond', ite_eq_right hcond]
  have hsub2 : (cartierMatrix b 5 2).submatrix e e =
      computableCartierMat1 c * computableCartierMat1 c := by
    rw [cartierMatrix_succ, hmap, ← Matrix.submatrix_mul_equiv _ _ e e e, hsub1]
  rw [← hsub2, Matrix.rank_submatrix]

private def ceCoeffFun : ℕ → ZMod 5
  | 1 => 3
  | 2 => 2
  | 3 => 4
  | 6 => 1
  | 7 => 4
  | 8 => 4
  | _ => 0

private theorem coeff_counterexamplePolyFiveEight (k : ℕ) :
    counterexamplePolyFiveEight.coeff k = ceCoeffFun k := by
  rw [counterexamplePolyFiveEight_def]
  simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | k + 9 =>
    simp [ceCoeffFun, show k + 9 ≠ 8 by omega, show k + 9 ≠ 7 by omega,
      show k + 9 ≠ 6 by omega, show k + 9 ≠ 3 by omega, show k + 9 ≠ 2 by omega]

private def monoEightCoeffFun (k : ℕ) : ZMod 5 :=
  if k = 8 then 1 else 0

private theorem coeff_X_pow_eight (k : ℕ) :
    ((X : (ZMod 5)[X]) ^ 8).coeff k = monoEightCoeffFun k := by
  rw [Polynomial.coeff_X_pow, monoEightCoeffFun]

private def ceRowVec (uτ : holomorphicExpFinset 5 8) : ZMod 5 :=
  if uτ.1 = (0, 0) ∨ uτ.1 = (1, 0) then 1 else 0

private def ceColVec (ij : holomorphicExpFinset 5 8) : ZMod 5 :=
  if ij.1 = (1, 2) ∨ ij.1 = (2, 2) then 2 else if ij.1 = (0, 3) then 1 else 0

private theorem computableCartierMat1_ce_sq_apply :
    ∀ uτ ij : holomorphicExpFinset 5 8,
      (computableCartierMat1 ceCoeffFun * computableCartierMat1 ceCoeffFun) uτ ij =
        ceRowVec uτ * ceColVec ij := by
  decide

/-- On `y ^ 5 - y = counterexamplePolyFiveEight(x)` over `ZMod 5`, `rk(C ^ 2) = 1`. -/
theorem cartierRank_counterexamplePolyFiveEight_two_eq_one :
    cartierRank (ZMod 5) (FunctionField (ZMod 5) 5 counterexamplePolyFiveEight) 5 2 = 1 := by
  rw [← rank_cartierMatrix (holomorphicMonomialBasis (ZMod 5) 5 counterexamplePolyFiveEight) 5 2,
    cartierMatrix_two_eq_sq_computable natDegree_counterexamplePolyFiveEight
      coeff_counterexamplePolyFiveEight]
  have hrange :
      LinearMap.range
        (computableCartierMat1 ceCoeffFun * computableCartierMat1 ceCoeffFun).mulVecLin =
        Submodule.span (ZMod 5) {ceRowVec} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv :
          (computableCartierMat1 ceCoeffFun * computableCartierMat1 ceCoeffFun).mulVecLin v =
            (∑ ij : holomorphicExpFinset 5 8, ceColVec ij * v ij) • ceRowVec := by
        ext uτ
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        change (computableCartierMat1 ceCoeffFun * computableCartierMat1 ceCoeffFun) uτ ij *
          v ij = _
        rw [computableCartierMat1_ce_sq_apply]
        ring
      rw [hv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      let j₀ : holomorphicExpFinset 5 8 := ⟨(0, 3), by decide⟩
      refine ⟨Pi.single j₀ 1, ?_⟩
      ext uτ
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
      · rw [Pi.single_eq_same, mul_one, computableCartierMat1_ce_sq_apply]
        have hj₀ : ceColVec j₀ = 1 := by decide
        rw [hj₀, mul_one]
      · intro ij _ hne
        rw [Pi.single_eq_of_ne hne, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
  have hne : (ceRowVec : holomorphicExpFinset 5 8 → ZMod 5) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ⟨(0, 0), by decide⟩
    revert this
    decide
  rw [Matrix.rank, hrange, finrank_span_singleton hne]

private def monoVec0 : holomorphicExpFinset 5 8 → ZMod 5 :=
  fun uτ ↦ if uτ.1 = (0, 0) then 1 else 0

private def monoVec1 : holomorphicExpFinset 5 8 → ZMod 5 :=
  fun uτ ↦ if uτ.1 = (1, 0) then 1 else 0

private theorem computableCartierMat1_mono_sq_apply :
    ∀ uτ ij : holomorphicExpFinset 5 8,
      (computableCartierMat1 monoEightCoeffFun * computableCartierMat1 monoEightCoeffFun) uτ ij =
        (if ij.1 = (0, 3) then 4 else 0) * monoVec0 uτ +
          (if ij.1 = (1, 2) then 2 else 0) * monoVec1 uτ := by
  decide

/-- On the monomial curve `y ^ 5 - y = x ^ 8` over `ZMod 5`, `rk(C ^ 2) = 2`. -/
theorem cartierRank_monomial_five_eight_two_eq_two :
    cartierRank (ZMod 5) (ArtinSchreierMonomial.FunctionField (ZMod 5) 5 8) 5 2 = 2 := by
  let _ : Fact (¬ 5 ∣ ((X : (ZMod 5)[X]) ^ 8).natDegree) :=
    ⟨not_dvd_natDegree_X_pow (ZMod 5) 5 8⟩
  rw [← cartierRank_X_pow (ZMod 5) 5 8 2,
    ← rank_cartierMatrix (holomorphicMonomialBasis (ZMod 5) 5 ((X : (ZMod 5)[X]) ^ 8)) 5 2,
    cartierMatrix_two_eq_sq_computable (natDegree_X_pow 8) coeff_X_pow_eight]
  let j₀ : holomorphicExpFinset 5 8 := ⟨(0, 3), by decide⟩
  let j₁ : holomorphicExpFinset 5 8 := ⟨(1, 2), by decide⟩
  have hrange :
      LinearMap.range
        (computableCartierMat1 monoEightCoeffFun *
          computableCartierMat1 monoEightCoeffFun).mulVecLin =
      Submodule.span (ZMod 5) (Set.range ![monoVec0, monoVec1]) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv :
          (computableCartierMat1 monoEightCoeffFun *
            computableCartierMat1 monoEightCoeffFun).mulVecLin v =
            (4 * v j₀) • monoVec0 + (2 * v j₁) • monoVec1 := by
        ext uτ
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        have hsum :
            (∑ ij : holomorphicExpFinset 5 8,
              (computableCartierMat1 monoEightCoeffFun *
                computableCartierMat1 monoEightCoeffFun) uτ ij * v ij) =
            (∑ ij : holomorphicExpFinset 5 8,
              (if ij.1 = (0, 3) then 4 else 0) * monoVec0 uτ * v ij) +
            (∑ ij : holomorphicExpFinset 5 8,
              (if ij.1 = (1, 2) then 2 else 0) * monoVec1 uτ * v ij) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [computableCartierMat1_mono_sq_apply]
          ring
        change (∑ ij : holomorphicExpFinset 5 8,
          (computableCartierMat1 monoEightCoeffFun *
            computableCartierMat1 monoEightCoeffFun) uτ ij * v ij) = _
        rw [hsum, Finset.sum_eq_single j₀, Finset.sum_eq_single j₁]
        · simp only [j₀, j₁, ↓reduceIte]
          ring
        · intro ij _ hne
          have : ij.1 ≠ (1, 2) := fun h ↦ hne (Subtype.ext h)
          simp [this]
        · intro hnot; exact (hnot (Finset.mem_univ j₁)).elim
        · intro ij _ hne
          have : ij.1 ≠ (0, 3) := fun h ↦ hne (Subtype.ext h)
          simp [this]
        · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
      rw [hv]
      exact add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      fin_cases idx
      · refine ⟨Pi.single j₀ 4, ?_⟩
        ext uτ
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
        · rw [Pi.single_eq_same]
          change (computableCartierMat1 monoEightCoeffFun *
            computableCartierMat1 monoEightCoeffFun) uτ j₀ * 4 = monoVec0 uτ
          rw [computableCartierMat1_mono_sq_apply]
          simp only [j₀, ↓reduceIte, Prod.mk.injEq, zero_ne_one, false_and, zero_mul, add_zero]
          have h16 : (4 : ZMod 5) * 4 = 1 := by decide
          calc (4 * monoVec0 uτ) * 4 = (4 * 4) * monoVec0 uτ := by ring
            _ = 1 * monoVec0 uτ := by rw [h16]
            _ = monoVec0 uτ := one_mul _
        · intro ij _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
      · refine ⟨Pi.single j₁ 3, ?_⟩
        ext uτ
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j₁]
        · rw [Pi.single_eq_same]
          change (computableCartierMat1 monoEightCoeffFun *
            computableCartierMat1 monoEightCoeffFun) uτ j₁ * 3 = monoVec1 uτ
          rw [computableCartierMat1_mono_sq_apply]
          simp only [j₁, ↓reduceIte, Prod.mk.injEq, one_ne_zero, false_and, zero_mul, zero_add]
          have h6 : (2 : ZMod 5) * 3 = 1 := by decide
          calc (2 * monoVec1 uτ) * 3 = (2 * 3) * monoVec1 uτ := by ring
            _ = 1 * monoVec1 uτ := by rw [h6]
            _ = monoVec1 uτ := one_mul _
        · intro ij _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ j₁)).elim
  have hli : LinearIndependent (ZMod 5) ![monoVec0, monoVec1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    fin_cases i
    · have h0 := congrFun hg ⟨(0, 0), by decide⟩
      simpa [monoVec0, monoVec1] using h0
    · have h1 := congrFun hg ⟨(1, 0), by decide⟩
      simpa [monoVec0, monoVec1] using h1
  rw [Matrix.rank, hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- On `y ^ 5 - y = counterexamplePolyFiveEight(x)` over `ZMod 5`, `dim_k ker(C ^ 2) = 13`. -/
theorem cartierKerDim_counterexamplePolyFiveEight_two_eq :
    cartierKerDim (ZMod 5) (FunctionField (ZMod 5) 5 counterexamplePolyFiveEight) 5 2 = 13 := by
  have hadd := cartierRank_add_cartierKerDim
    (isFunctionField (ZMod 5) 5 counterexamplePolyFiveEight)
    (isIntegrallyClosedIn (ZMod 5) 5 counterexamplePolyFiveEight) 5 2
  rw [cartierRank_counterexamplePolyFiveEight_two_eq_one, genus_eq,
    natDegree_counterexamplePolyFiveEight] at hadd
  omega

/-- On `y ^ 5 - y = x ^ 8` over `ZMod 5`, `dim_k ker(C ^ 2) = 12`. -/
theorem cartierKerDim_monomial_five_eight_two_eq :
    cartierKerDim (ZMod 5) (ArtinSchreierMonomial.FunctionField (ZMod 5) 5 8) 5 2 = 12 := by
  have hadd := cartierRank_add_cartierKerDim
    (ArtinSchreierMonomial.isFunctionField (ZMod 5) 5 8)
    (ArtinSchreierMonomial.isIntegrallyClosedIn (ZMod 5) 5 8) 5 2
  have hg := ArtinSchreierMonomial.two_mul_genus (ZMod 5) 5 8
  rw [cartierRank_monomial_five_eight_two_eq_two] at hadd
  omega

/-- **Hypothesis-sharpness witness (`r = 2`, `deg f = 8 ≠ 5 ^ h + 1`)**: `rk(C_f ^ 2) = 1 < 2 =
rk(C_{x ^ 8} ^ 2)` over `ZMod 5`. -/
theorem cartierRank_counterexamplePolyFiveEight_two_lt_monomial :
    cartierRank (ZMod 5) (FunctionField (ZMod 5) 5 counterexamplePolyFiveEight) 5 2 <
      cartierRank (ZMod 5) (ArtinSchreierMonomial.FunctionField (ZMod 5) 5 8) 5 2 := by
  rw [cartierRank_counterexamplePolyFiveEight_two_eq_one,
    cartierRank_monomial_five_eight_two_eq_two]
  decide

/-- **Hypothesis-sharpness witness for kernel dimensions (`r = 2`, `deg f = 8 ≠ 5 ^ h + 1`)**:
`dim_k ker(C_{x ^ 8} ^ 2) = 12 < 13 = dim_k ker(C_f ^ 2)` over `ZMod 5`. -/
theorem cartierKerDim_monomial_lt_counterexamplePolyFiveEight_two :
    cartierKerDim (ZMod 5) (ArtinSchreierMonomial.FunctionField (ZMod 5) 5 8) 5 2 <
      cartierKerDim (ZMod 5) (FunctionField (ZMod 5) 5 counterexamplePolyFiveEight) 5 2 := by
  rw [cartierKerDim_monomial_five_eight_two_eq,
    cartierKerDim_counterexamplePolyFiveEight_two_eq]
  decide

end Counterexample

private lemma holomorphicExpFinset_eq_triIdxFinset {p h : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h) :
    holomorphicExpFinset p (p ^ h + 1) = GroenMatrix.triIdxFinset (p ^ (h - 1)) (p - 1) := by
  ext ⟨i, j⟩; rw [mem_holomorphicExpFinset_iff hp, GroenMatrix.mem_triIdxFinset_iff]; dsimp only
  have hph : p * p ^ (h - 1) = p ^ h := by rw [← pow_succ', Nat.sub_add_cancel hh]
  have h1 : (p - 1) * (p ^ h + 1 - 1) = p * ((p - 1) * p ^ (h - 1)) := by
    rw [Nat.add_sub_cancel, ← hph]; ring
  have h2 : p * i + (p ^ h + 1) * j + 2 = p * (i + j * p ^ (h - 1)) + j + 2 := by
    rw [← hph]; ring
  constructor
  · rintro ⟨hj, hineq⟩
    have : (p - 1 - j) * p ^ (h - 1) + j * p ^ (h - 1) = (p - 1) * p ^ (h - 1) := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    rw [h1, h2] at hineq; refine ⟨by omega, ?_⟩; by_contra hge
    have := Nat.mul_le_mul_left p (show (p - 1) * p ^ (h - 1) ≤ i + j * p ^ (h - 1) by omega); omega
  · rintro ⟨hj, hi⟩
    have : (p - 1 - j) * p ^ (h - 1) + j * p ^ (h - 1) = (p - 1) * p ^ (h - 1) := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have := Nat.mul_le_mul_left p (show i + j * p ^ (h - 1) + 1 ≤ (p - 1) * p ^ (h - 1) by omega)
    rw [mul_add, mul_one] at this; rw [h1, h2]; exact ⟨by omega, by omega⟩

private lemma cartierRank_ge_monomial_of_natDegree_eq_pow_add_one
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : ℕ) (hh : 1 ≤ h) [Fact (¬ p ∣ (p ^ h + 1))] (f : k[X]) [Fact (¬ p ∣ f.natDegree)]
    (hdeg : f.natDegree = p ^ h + 1) (r : ℕ) :
    cartierRank k (ArtinSchreierMonomial.FunctionField k p (p ^ h + 1)) p r ≤
      cartierRank k (FunctionField k p f) p r := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let g : k[X] := (X : k[X]) ^ (p ^ h + 1)
  let _ : Fact (¬ p ∣ g.natDegree) := ⟨not_dvd_natDegree_X_pow k p (p ^ h + 1)⟩
  have hsg : holomorphicExpFinset p g.natDegree = GroenMatrix.triIdxFinset (p ^ (h - 1)) (p - 1) :=
    (natDegree_X_pow (R := k) (p ^ h + 1)).symm ▸ holomorphicExpFinset_eq_triIdxFinset hp2 hh
  have hsf : holomorphicExpFinset p f.natDegree = GroenMatrix.triIdxFinset (p ^ (h - 1)) (p - 1) :=
    hdeg.symm ▸ holomorphicExpFinset_eq_triIdxFinset hp2 hh
  let mkE : ∀ {S T : Finset (ℕ × ℕ)}, S = T → (S ≃ T) := fun hST ↦
    ⟨fun x ↦ ⟨x.1, hST ▸ x.2⟩, fun x ↦ ⟨x.1, hST.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let c : ℕ → ℕ → k := fun τ j ↦ (-1 : k) ^ (j - τ) * (j.choose τ : k)
  have hc : ∀ τ j, τ ≤ j → j < p - 1 → c τ j ≠ 0 := fun τ j hτj hjp ↦
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (choose_ne_zero_of_lt_charP hτj (by omega))
  have hM1 : ∀ (q : k[X]) [Fact (¬ p ∣ q.natDegree)]
      (hs : holomorphicExpFinset p q.natDegree = GroenMatrix.triIdxFinset (p ^ (h - 1)) (p - 1)),
      Matrix.reindex (mkE hs) (mkE hs) (cartierMatrix (holomorphicMonomialBasis k p q) p 1) =
        GroenMatrix.stepMatrix p (p ^ (h - 1)) (p - 1)
          (fun τ j ↦ (Polynomial.C (c τ j) * q ^ (j - τ)).map
            (frobeniusEquiv k p).symm.toRingHom) := by
    intro q _ hs; ext uτ ij
    rw [Matrix.reindex_apply, Matrix.submatrix_apply,
      cartierMatrix_holomorphicMonomialBasis_one_apply, GroenMatrix.stepMatrix_apply]
    dsimp only [mkE, Equiv.coe_fn_symm_mk]
    split_ifs <;> [ (rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]; rfl) ; rfl ]
  have hmain := GroenMatrix.rank_monomial_iterated_le_and_eq_zero hp2 hh
    (frobeniusEquiv k p).symm (mkE hsg) (mkE hsf)
    (fun s ↦ cartierMatrix (holomorphicMonomialBasis k p g) p s)
    (cartierMatrix_zero ..) (fun s ↦ cartierMatrix_succ ..)
    (fun s ↦ cartierMatrix (holomorphicMonomialBasis k p f) p s)
    (cartierMatrix_zero ..) (fun s ↦ cartierMatrix_succ ..)
    f hdeg c hc (hM1 g hsg) (hM1 f hsf)
  rw [← cartierRank_X_pow k p (p ^ h + 1) r]
  by_cases hrh : r < h
  · rw [← (rank_cartierMatrix .. : (cartierMatrix (holomorphicMonomialBasis k p g) p r).rank = _),
      ← (rank_cartierMatrix .. : (cartierMatrix (holomorphicMonomialBasis k p f) p r).rank = _)]
    exact hmain.1 r hrh
  · have h0 : cartierRank k (FunctionField k p g) p h = 0 := by
      rw [← (rank_cartierMatrix .. : (cartierMatrix (holomorphicMonomialBasis k p g) p h).rank = _),
        hmain.2]
      change Module.finrank k (LinearMap.range (0 : Matrix _ _ k).mulVecLin) = 0; simp
    have hle := cartierRank_antitone (isFunctionField k p g) p (show h ≤ r by omega)
    dsimp only [g] at h0 hle; omega

end ArtinSchreierPoly

private theorem cartierRank_monomial_congr (k : Type*) [Field k] [PerfectField k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {m₁ m₂ : ℕ} [Fact (¬ p ∣ m₁)] [Fact (¬ p ∣ m₂)]
    (hm : m₁ = m₂) (r : ℕ) :
    cartierRank k (ArtinSchreierMonomial.FunctionField k p m₁) p r =
      cartierRank k (ArtinSchreierMonomial.FunctionField k p m₂) p r := by subst hm; rfl

private theorem cartierKerDim_monomial_congr (k : Type*) [Field k] [PerfectField k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {m₁ m₂ : ℕ} [Fact (¬ p ∣ m₁)] [Fact (¬ p ∣ m₂)]
    (hm : m₁ = m₂) (r : ℕ) :
    cartierKerDim k (ArtinSchreierMonomial.FunctionField k p m₁) p r =
      cartierKerDim k (ArtinSchreierMonomial.FunctionField k p m₂) p r := by subst hm; rfl

/-- **Sharpness of the `deg f = p ^ h + 1` hypothesis for higher Cartier iterates**: there exist a
prime `p` and a polynomial `f : (ZMod p)[X]` with `p ∤ deg f` and `∀ h, deg f ≠ p ^ h + 1` whose
Artin–Schreier curve has strictly smaller second-iterate Cartier rank and strictly larger
second-iterate Cartier kernel dimension than the monomial curve `y ^ p - y = x ^ (deg f)`. -/
theorem exists_artinSchreierPoly_cartierRank_two_lt_monomial :
    ∃ (p : ℕ) (_ : Fact p.Prime) (f : (ZMod p)[X]) (_ : Fact (¬ p ∣ f.natDegree)),
      (∀ h : ℕ, f.natDegree ≠ p ^ h + 1) ∧
      cartierRank (ZMod p) (TauCeti.ArtinSchreierPoly.FunctionField (ZMod p) p f) p 2 <
        cartierRank (ZMod p)
          (ArtinSchreierMonomial.FunctionField (ZMod p) p f.natDegree) p 2 ∧
      cartierKerDim (ZMod p)
          (ArtinSchreierMonomial.FunctionField (ZMod p) p f.natDegree) p 2 <
        cartierKerDim (ZMod p) (TauCeti.ArtinSchreierPoly.FunctionField (ZMod p) p f) p 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let hdeg58 : Fact (¬ 5 ∣ ArtinSchreierPoly.counterexamplePolyFiveEight.natDegree) :=
    ⟨ArtinSchreierPoly.not_dvd_natDegree_counterexamplePolyFiveEight⟩
  let _ : Fact (¬ 5 ∣ 8) := ⟨by decide⟩
  refine ⟨5, inferInstance, ArtinSchreierPoly.counterexamplePolyFiveEight,
    hdeg58, ArtinSchreierPoly.natDegree_counterexamplePolyFiveEight_ne_pow_add_one, ?_, ?_⟩
  · rw [cartierRank_monomial_congr (ZMod 5) 5
      ArtinSchreierPoly.natDegree_counterexamplePolyFiveEight 2]
    exact ArtinSchreierPoly.cartierRank_counterexamplePolyFiveEight_two_lt_monomial
  · rw [cartierKerDim_monomial_congr (ZMod 5) 5
      ArtinSchreierPoly.natDegree_counterexamplePolyFiveEight 2]
    exact ArtinSchreierPoly.cartierKerDim_monomial_lt_counterexamplePolyFiveEight_two

/-! ### 5. Groen's higher-iterate bound for `deg f = p ^ h + 1` -/

section GroenTheorem

local instance instFactIrreducibleEquationPolynomialXPowGroen
    (k : Type*) [Field k] (p m : ℕ) [Fact p.Prime] [CharP k p] [Fact (¬ p ∣ m)] :
    Fact (Irreducible (TauCeti.ArtinSchreierPoly.equationPolynomial k p ((X : k[X]) ^ m))) :=
  ⟨ArtinSchreierPoly.irreducible_equationPolynomial_X_pow k p m⟩

/-- **Groen's Higher-Iterate Cartier Kernel Bound for `deg f = p ^ h + 1`**
(S. R. Groen, *"Powers of the Cartier operator on Artin–Schreier covers"*, *Int. J. Number Theory*
**20** (2024), no. 7, 1901–1941, Theorem 6.16, `doi:10.1142/s1793042124500945`,
`arXiv:2208.06504`):

Over a perfect field `k` of prime characteristic `p`, let `f ∈ k[X]` be any polynomial of degree
`p ^ h + 1` with `p ∤ (p ^ h + 1)`. Then for every iterate `r ≥ 0` of the regular Cartier operator
`C` on `H ^ 0(C, Ω ^ 1)`, the kernel dimension of `y ^ p - y = f(x)` is bounded above by that of
the monomial Artin–Schreier curve `y ^ p - y = x ^ (p ^ h + 1)`. Proved unconditionally under
standard Lean axioms via triangular shift-invariant pivot analysis on iterated Cartier–Manin step
matrices. -/
theorem groen_artinSchreier_cartierKerDim_le_monomial
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : ℕ) [Fact (¬ p ∣ (p ^ h + 1))] (f : k[X]) [Fact (¬ p ∣ f.natDegree)]
    (hdeg : f.natDegree = p ^ h + 1) (r : ℕ) :
    cartierKerDim k (TauCeti.ArtinSchreierPoly.FunctionField k p f) p r ≤
      cartierKerDim k (ArtinSchreierMonomial.FunctionField k p (p ^ h + 1)) p r := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · let _ : Fact (¬ p ∣ 2) := ⟨by simpa using (Fact.out : ¬ p ∣ (p ^ 0 + 1))⟩
    exact ArtinSchreierPoly.cartierKerDim_le_monomial_of_natDegree_eq_two k p f hdeg r
  · have hrk :=
      ArtinSchreierPoly.cartierRank_ge_monomial_of_natDegree_eq_pow_add_one k p h hh f hdeg r
    have := cartierRank_add_cartierKerDim (TauCeti.ArtinSchreierPoly.isFunctionField k p f)
      (TauCeti.ArtinSchreierPoly.isIntegrallyClosedIn k p f) p r
    have := cartierRank_add_cartierKerDim (ArtinSchreierMonomial.isFunctionField k p (p ^ h + 1))
      (ArtinSchreierMonomial.isIntegrallyClosedIn k p (p ^ h + 1)) p r
    have hg := TauCeti.ArtinSchreierPoly.two_mul_genus k p f
    have := ArtinSchreierMonomial.two_mul_genus k p (p ^ h + 1); rw [hdeg] at hg; omega

/-- **Groen's higher-iterate Cartier-rank lower bound**: for every polynomial `f ∈ k[X]` of degree
`p ^ h + 1` (`p ∤ (p ^ h + 1)`) over a perfect field `k` of characteristic `p` and every `r : ℕ`,
`rk(C_{x ^ (p ^ h + 1)} ^ r) ≤ rk(C_f ^ r)`. -/
theorem groen_artinSchreier_cartierRank_ge_monomial
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : ℕ) [Fact (¬ p ∣ (p ^ h + 1))] (f : k[X]) [Fact (¬ p ∣ f.natDegree)]
    (hdeg : f.natDegree = p ^ h + 1) (r : ℕ) :
    cartierRank k (ArtinSchreierMonomial.FunctionField k p (p ^ h + 1)) p r ≤
      cartierRank k (TauCeti.ArtinSchreierPoly.FunctionField k p f) p r := by
  have := groen_artinSchreier_cartierKerDim_le_monomial k p h f hdeg r
  have := cartierRank_add_cartierKerDim (TauCeti.ArtinSchreierPoly.isFunctionField k p f)
    (TauCeti.ArtinSchreierPoly.isIntegrallyClosedIn k p f) p r
  have := cartierRank_add_cartierKerDim (ArtinSchreierMonomial.isFunctionField k p (p ^ h + 1))
    (ArtinSchreierMonomial.isIntegrallyClosedIn k p (p ^ h + 1)) p r
  have hg := TauCeti.ArtinSchreierPoly.two_mul_genus k p f
  have := ArtinSchreierMonomial.two_mul_genus k p (p ^ h + 1); rw [hdeg] at hg; omega

/-- Polynomial-model form of Groen's higher-iterate Cartier kernel-dimension bound, comparing
`TauCeti.ArtinSchreierPoly.FunctionField k p f` directly against
`TauCeti.ArtinSchreierPoly.FunctionField k p (X ^ (p ^ h + 1))`. -/
theorem groen_artinSchreier_cartierKerDim_le_X_pow_add_one
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : ℕ) [Fact (¬ p ∣ (p ^ h + 1))] (f : k[X]) [Fact (¬ p ∣ f.natDegree)]
    (hdeg : f.natDegree = p ^ h + 1) (r : ℕ) :
    cartierKerDim k (TauCeti.ArtinSchreierPoly.FunctionField k p f) p r ≤
      cartierKerDim k (TauCeti.ArtinSchreierPoly.FunctionField k p (X ^ (p ^ h + 1))) p r := by
  rw [ArtinSchreierPoly.cartierKerDim_X_pow]
  exact groen_artinSchreier_cartierKerDim_le_monomial k p h f hdeg r

/-- Polynomial-model form of Groen's higher-iterate Cartier-rank lower bound, comparing
`TauCeti.ArtinSchreierPoly.FunctionField k p f` directly against
`TauCeti.ArtinSchreierPoly.FunctionField k p (X ^ (p ^ h + 1))`. -/
theorem groen_artinSchreier_cartierRank_ge_X_pow_add_one
    (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : ℕ) [Fact (¬ p ∣ (p ^ h + 1))] (f : k[X]) [Fact (¬ p ∣ f.natDegree)]
    (hdeg : f.natDegree = p ^ h + 1) (r : ℕ) :
    cartierRank k (TauCeti.ArtinSchreierPoly.FunctionField k p (X ^ (p ^ h + 1))) p r ≤
      cartierRank k (TauCeti.ArtinSchreierPoly.FunctionField k p f) p r := by
  rw [ArtinSchreierPoly.cartierRank_X_pow]
  exact groen_artinSchreier_cartierRank_ge_monomial k p h f hdeg r

example :
    let f : (ZMod 5)[X] := X ^ 26 + X
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (¬ 5 ∣ (5 ^ 2 + 1)) := ⟨by decide⟩
    let _ : Fact (¬ 5 ∣ f.natDegree) := ⟨by
      have hdeg : f.natDegree = 26 := by dsimp [f]; compute_degree!
      rw [hdeg]; decide⟩
    cartierKerDim (ZMod 5) (TauCeti.ArtinSchreierPoly.FunctionField (ZMod 5) 5 f) 5 2 ≤
      cartierKerDim (ZMod 5) (ArtinSchreierMonomial.FunctionField (ZMod 5) 5 (5 ^ 2 + 1)) 5 2 := by
  intro f _ _ _
  exact groen_artinSchreier_cartierKerDim_le_monomial (ZMod 5) 5 2 f (by dsimp [f]; compute_degree!)
    2

end GroenTheorem

end PaperLib.FunctionField
