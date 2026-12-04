module

public import PaperLib.RepresentationTheory.KazhdanLusztig.NilHecke
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable

/-!
# Quiver Hecke Parameter Matrices, Cartan Homogeneity, and Braid Divided Differences

This module formalizes Khovanov–Lauda–Rouquier (quiver Hecke) parameter matrices over two-variable
polynomial rings, symmetrizable Cartan homogeneity, three-variable KLR braid divided differences,
and ordered monomial evaluations into associative algebras. All results are proved under standard
Lean axioms:

1. **Swap involution and parameter matrices (`PaperLib.QuiverHecke.varSwap`,
   `NilHecke.IsParameterMatrix`)**: variable-swap involution on `MvPolynomial (Fin 2) R`,
   direct specialization of `NilHecke.IsParameterMatrix` to `(varSwap R).toRingHom`, and base
   change along `MvPolynomial.map`.
2. **Cartan homogeneity (`PaperLib.QuiverHecke.pairWeight`,
   `PaperLib.QuiverHecke.IsCartanHomogeneous`, `PaperLib.QuiverHecke.cartanParameterMatrix`)**:
   integer degree law `2 d_i p + 2 d_j q = -2 d_i a_{ij}`, `MvPolynomial.IsWeightedHomogeneous`
   bridge, standard Cartan matrices, and type `A₂` witnesses.
3. **KLR braid divided differences (`PaperLib.QuiverHecke.embed01`,
   `PaperLib.QuiverHecke.embed21`, `PaperLib.QuiverHecke.klrBraidDiff`,
   `PaperLib.QuiverHecke.braidDiffMatrix`)**: geometric-sum expansion, uniqueness via regularity
   of `X 0 - X 2`, outer-variable symmetry, and Cartan support degree law.
4. **Ordered evaluations (`PaperLib.QuiverHecke.evalPair`, `PaperLib.QuiverHecke.evalTriple`)**:
   ordered monomial evaluations in associative `R`-algebras `B`,
   `aeval`/`AlgHom`/`MulOpposite`/`Commute` APIs, multiplicativity, swap symmetry, and
   three-variable braid identities.

## Main definitions

* `PaperLib.QuiverHecke.varSwap`, `PaperLib.QuiverHecke.pairWeight`,
  `PaperLib.QuiverHecke.IsCartanHomogeneous`, `PaperLib.QuiverHecke.cartanParameterMatrix`,
  `PaperLib.QuiverHecke.typeA2Symmetrizable`, `PaperLib.QuiverHecke.typeA2ParameterMatrix`
* `PaperLib.QuiverHecke.embed01`, `PaperLib.QuiverHecke.embed21`,
  `PaperLib.QuiverHecke.klrBraidDiff`, `PaperLib.QuiverHecke.braidDiffMatrix`
* `PaperLib.QuiverHecke.evalPair`, `PaperLib.QuiverHecke.evalTriple`

## Main results

* `PaperLib.QuiverHecke.isParameterMatrix_map_mvPolynomialMap`,
  `PaperLib.QuiverHecke.isCartanHomogeneous_iff_isWeightedHomogeneous`,
  `PaperLib.QuiverHecke.isParameterMatrix_cartanParameterMatrix`,
  `PaperLib.QuiverHecke.isCartanHomogeneous_cartanParameterMatrix`
* `PaperLib.QuiverHecke.mul_klrBraidDiff`, `PaperLib.QuiverHecke.klrBraidDiff_eq_iff`,
  `PaperLib.QuiverHecke.rename_swap_zero_two_klrBraidDiff`,
  `PaperLib.QuiverHecke.exists_eq_C_of_cartan_eq_zero`,
  `PaperLib.QuiverHecke.braidDiffMatrix_eq_zero_of_cartan_eq_zero`,
  `PaperLib.QuiverHecke.braidDiffMatrix_support_degree`
* `PaperLib.QuiverHecke.evalPair_mul_of_commute`,
  `PaperLib.QuiverHecke.evalPair_parameterMatrix_swap`,
  `PaperLib.QuiverHecke.evalTriple_mul_of_commute`,
  `PaperLib.QuiverHecke.sub_mul_evalTriple_klrBraidDiff`,
  `PaperLib.QuiverHecke.evalTriple_swap_outer_klrBraidDiff`

## References

* Mikhail Khovanov and Aaron D. Lauda, *A diagrammatic approach to categorification of quantum
  groups I*, Represent. Theory 13 (2009), 309–347, `doi:10.1090/S1088-4165-09-00346-X`.
* Mikhail Khovanov and Aaron D. Lauda, *A diagrammatic approach to categorification of quantum
  groups II*, Trans. Amer. Math. Soc. 363 (2011), no. 5, 2685–2700,
  `doi:10.1090/s0002-9947-2010-05210-9` (`arXiv:0804.2080`).
* Raphaël Rouquier, *2-Kac–Moody algebras*, 2008, `doi:10.48550/arxiv.0812.5023`.
* Raphaël Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, Algebra Colloq. 19 (2012),
  no. 2, 359–410, `doi:10.1142/s1005386712000247`.
-/

public section

open scoped Matrix

namespace PaperLib.QuiverHecke

section VarSwapAPI

/-- Variable-swap `R`-algebra involution on `MvPolynomial (Fin 2) R` exchanging `X 0` and `X 1`. -/
@[expose] noncomputable def varSwap (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.renameEquiv R (Equiv.swap 0 1)

/-- Definitional unfolding of `varSwap` as `MvPolynomial.renameEquiv R (Equiv.swap 0 1)`. -/
lemma varSwap_def (R : Type*) [CommSemiring R] :
    varSwap R = MvPolynomial.renameEquiv R (Equiv.swap 0 1) := rfl

variable {R : Type*} [CommSemiring R]

/-- `varSwap R` sends the first indeterminate `X 0` to `X 1`. -/
@[simp, grind =] lemma varSwap_X_zero : varSwap R (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [varSwap_def]

/-- `varSwap R` sends the second indeterminate `X 1` to `X 0`. -/
@[simp, grind =] lemma varSwap_X_one : varSwap R (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  simp [varSwap_def]

/-- `varSwap R` fixes constant polynomials `MvPolynomial.C r`. -/
@[simp, grind =] lemma varSwap_C (r : R) : varSwap R (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [varSwap_def]

/-- `varSwap R` is self-inverse as an algebra equivalence. -/
@[simp, grind =] lemma varSwap_symm : (varSwap R).symm = varSwap R := by
  rw [varSwap_def, MvPolynomial.renameEquiv_symm, Equiv.symm_swap]

/-- Applying `varSwap R` twice recovers the original polynomial. -/
@[simp, grind =] lemma varSwap_varSwap (P : MvPolynomial (Fin 2) R) :
    varSwap R (varSwap R P) = P := by
  have h := (varSwap R).symm_apply_apply P; rwa [varSwap_symm] at h

/-- Action of `varSwap R` on a monomial `MvPolynomial.monomial m r`. -/
lemma varSwap_monomial (m : Fin 2 →₀ ℕ) (r : R) :
    varSwap R (MvPolynomial.monomial m r) =
      MvPolynomial.monomial (m.equivMapDomain (Equiv.swap 0 1)) r := by
  rw [varSwap_def, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_monomial]
  exact congrArg (fun d : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial d r)
    (Finsupp.ext fun i ↦ Finsupp.mapDomain_equiv_apply (f := Equiv.swap (0 : Fin 2) 1) m i)

end VarSwapAPI

section ParameterMatrixSemiring

variable {I R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Base change of a quiver Hecke parameter matrix along a ring homomorphism `f : R →+* S`. -/
theorem isParameterMatrix_map_mvPolynomialMap (f : R →+* S)
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) [NilHecke.IsParameterMatrix (varSwap R).toRingHom Q] :
    NilHecke.IsParameterMatrix (varSwap S).toRingHom (Q.map (MvPolynomial.map f)) :=
  NilHecke.IsParameterMatrix.map (MvPolynomial.map f) (varSwap R).toRingHom (varSwap S).toRingHom
    (fun P ↦ by simp [varSwap_def, MvPolynomial.map_rename]) Q

end ParameterMatrixSemiring

section PairWeightAndClass

variable {I J R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Pair weight `Fin 2 → ℕ` attached to vertices `(i, j)` of `A`, assigning `2 * A.symmetrizer i`
to `0` and `2 * A.symmetrizer j` to `1`. -/
@[expose] def pairWeight (A : TauCeti.SymmetrizableDatum I) (i j : I) : Fin 2 → ℕ :=
  Fin.cons (2 * A.symmetrizer i) (Fin.cons (2 * A.symmetrizer j) finZeroElim)

/-- Definitional unfolding of `pairWeight A i j`. -/
lemma pairWeight_def (A : TauCeti.SymmetrizableDatum I) (i j : I) :
    pairWeight A i j =
      Fin.cons (2 * A.symmetrizer i) (Fin.cons (2 * A.symmetrizer j) finZeroElim) := rfl

/-- The weight of the first variable under `pairWeight A i j` is `2 * A.symmetrizer i`. -/
@[simp, grind =] lemma pairWeight_zero (A : TauCeti.SymmetrizableDatum I) (i j : I) :
    pairWeight A i j 0 = 2 * A.symmetrizer i := rfl

/-- The weight of the second variable under `pairWeight A i j` is `2 * A.symmetrizer j`. -/
@[simp, grind =] lemma pairWeight_one (A : TauCeti.SymmetrizableDatum I) (i j : I) :
    pairWeight A i j 1 = 2 * A.symmetrizer j := rfl

/-- Explicit expansion of `Finsupp.weight (pairWeight A i j) m` for a bivariate exponent `m`. -/
lemma weight_pairWeight (A : TauCeti.SymmetrizableDatum I) (i j : I) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (pairWeight A i j) m =
      2 * A.symmetrizer i * m 0 + 2 * A.symmetrizer j * m 1 := by
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_two, pairWeight_zero, pairWeight_one]; ring

/-- A matrix `Q : Matrix I I (MvPolynomial (Fin 2) R)` is Cartan-homogeneous for `A` if for all
`i ≠ j`, every `m ∈ (Q i j).support` satisfies
`(2 * d_i) * m_0 + (2 * d_j) * m_1 = -2 * d_i * a_{i, j}`. -/
class IsCartanHomogeneous (A : TauCeti.SymmetrizableDatum I)
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) : Prop where
  /-- Off-diagonal integer weighted degree identity on the support of `Q i j`. -/
  homogeneous_offDiag :
    ∀ i j : I, i ≠ j → ∀ m ∈ (Q i j).support,
      (2 * (A.symmetrizer i : ℤ)) * (m 0 : ℤ) + (2 * (A.symmetrizer j : ℤ)) * (m 1 : ℤ) =
        -2 * (A.symmetrizer i : ℤ) * A.cartan i j

/-- Characterization of `IsCartanHomogeneous A Q` by the off-diagonal support degree law. -/
@[grind =] lemma isCartanHomogeneous_iff (A : TauCeti.SymmetrizableDatum I)
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) :
    IsCartanHomogeneous A Q ↔
      ∀ i j : I, i ≠ j → ∀ m ∈ (Q i j).support,
        (2 * (A.symmetrizer i : ℤ)) * (m 0 : ℤ) + (2 * (A.symmetrizer j : ℤ)) * (m 1 : ℤ) =
          -2 * (A.symmetrizer i : ℤ) * A.cartan i j :=
  ⟨fun h ↦ h.homogeneous_offDiag, fun h ↦ ⟨h⟩⟩

/-- Equivalence between `PaperLib.QuiverHecke.IsCartanHomogeneous` and off-diagonal weighted
homogeneity `MvPolynomial.IsWeightedHomogeneous (pairWeight A i j) (Q i j) (2 * d_i * |a_{i, j}|)`.
-/
theorem isCartanHomogeneous_iff_isWeightedHomogeneous (A : TauCeti.SymmetrizableDatum I)
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) :
    IsCartanHomogeneous A Q ↔
      ∀ i j : I, i ≠ j →
        MvPolynomial.IsWeightedHomogeneous (pairWeight A i j) (Q i j)
          (2 * A.symmetrizer i * (A.cartan i j).natAbs) := by
  constructor
  · intro h i j hij m hm
    have hdeg := h.homogeneous_offDiag i j hij m (MvPolynomial.mem_support_iff.mpr hm)
    have habs := Int.ofNat_natAbs_of_nonpos (A.offDiag_nonpos i j hij)
    rw [weight_pairWeight]; apply Int.ofNat.inj
    change ((2 * A.symmetrizer i * m 0 + 2 * A.symmetrizer j * m 1 : ℕ) : ℤ) =
      ((2 * A.symmetrizer i * (A.cartan i j).natAbs : ℕ) : ℤ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, habs]
    exact hdeg.trans (by ring)
  · intro h
    refine ⟨fun i j hij m hm ↦ ?_⟩
    have hwz : ((2 * A.symmetrizer i * m 0 + 2 * A.symmetrizer j * m 1 : ℕ) : ℤ) =
        ((2 * A.symmetrizer i * (A.cartan i j).natAbs : ℕ) : ℤ) :=
      congrArg Nat.cast
        ((weight_pairWeight A i j m).symm.trans (h i j hij (MvPolynomial.mem_support_iff.mp hm)))
    have habs := Int.ofNat_natAbs_of_nonpos (A.offDiag_nonpos i j hij)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, habs] at hwz
    exact hwz.trans (by ring)

/-- The zero matrix is Cartan-homogeneous for every symmetrizable Cartan datum `A`. -/
instance instIsCartanHomogeneousZero (A : TauCeti.SymmetrizableDatum I) :
    IsCartanHomogeneous A (0 : Matrix I I (MvPolynomial (Fin 2) R)) :=
  ⟨fun _ _ _ _ hm ↦ by simp at hm⟩

/-- Sum closure of Cartan-homogeneous matrices for `A`. -/
instance instIsCartanHomogeneousAdd (A : TauCeti.SymmetrizableDatum I)
    (Q₁ Q₂ : Matrix I I (MvPolynomial (Fin 2) R))
    [IsCartanHomogeneous A Q₁] [IsCartanHomogeneous A Q₂] : IsCartanHomogeneous A (Q₁ + Q₂) := by
  rw [isCartanHomogeneous_iff_isWeightedHomogeneous]; intro i j hij
  exact ((isCartanHomogeneous_iff_isWeightedHomogeneous A Q₁).mp ‹_› i j hij).add
    ((isCartanHomogeneous_iff_isWeightedHomogeneous A Q₂).mp ‹_› i j hij)

/-- Scalar multiplication closure of Cartan-homogeneous matrices over `R`. -/
instance instIsCartanHomogeneousSMul (A : TauCeti.SymmetrizableDatum I) (r : R)
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) [IsCartanHomogeneous A Q] :
    IsCartanHomogeneous A (r • Q) := by
  rw [isCartanHomogeneous_iff_isWeightedHomogeneous]; intro i j hij
  exact (MvPolynomial.weightedHomogeneousSubmodule R (pairWeight A i j) _).smul_mem r
    ((isCartanHomogeneous_iff_isWeightedHomogeneous A Q).mp ‹_› i j hij)

/-- Base change of Cartan homogeneity along a ring homomorphism `f : R →+* S`. -/
theorem IsCartanHomogeneous.map_mvPolynomialMap (A : TauCeti.SymmetrizableDatum I) (f : R →+* S)
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) [IsCartanHomogeneous A Q] :
    IsCartanHomogeneous A (Q.map (MvPolynomial.map f)) :=
  ⟨fun i j hij m hm ↦ IsCartanHomogeneous.homogeneous_offDiag (A := A) (Q := Q) i j hij m
    (MvPolynomial.support_map_subset f (Q i j) hm)⟩

/-- Restriction of Cartan homogeneity along an index embedding `g : J ↪ I`. -/
instance instIsCartanHomogeneousRestrict (A : TauCeti.SymmetrizableDatum I) (g : J ↪ I)
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) [IsCartanHomogeneous A Q] :
    IsCartanHomogeneous (A.restrict g) (Q.submatrix g g) where
  homogeneous_offDiag i j hij m hm := by
    simp only [TauCeti.SymmetrizableDatum.restrict_symmetrizer, Function.comp_apply,
      TauCeti.SymmetrizableDatum.restrict_cartan, Matrix.submatrix_apply]
    exact IsCartanHomogeneous.homogeneous_offDiag (A := A) (Q := Q) (g i) (g j)
      (g.injective.ne hij) m hm

end PairWeightAndClass

section StandardCartanMatrix

variable {I R : Type*} [CommRing R]

/-- Negation closure of Cartan-homogeneous matrices over a commutative ring `R`. -/
instance instIsCartanHomogeneousNeg (A : TauCeti.SymmetrizableDatum I)
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) [IsCartanHomogeneous A Q] :
    IsCartanHomogeneous A (-Q) := by
  rw [isCartanHomogeneous_iff_isWeightedHomogeneous]; intro i j hij
  exact (MvPolynomial.weightedHomogeneousSubmodule R (pairWeight A i j) _).neg_mem
    ((isCartanHomogeneous_iff_isWeightedHomogeneous A Q).mp ‹_› i j hij)

/-- Standard Cartan parameter matrix `Q^{\mathrm{Cartan}}(A, t)` attached to `(A, t)`. -/
@[expose] noncomputable def cartanParameterMatrix [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (t : Matrix I I R) :
    Matrix I I (MvPolynomial (Fin 2) R) :=
  Matrix.of fun i j ↦ if i = j then 0 else if A.cartan i j = 0 then MvPolynomial.C (t i j) else
    MvPolynomial.C (t i j) * MvPolynomial.X 0 ^ (A.cartan i j).natAbs +
      MvPolynomial.C (t j i) * MvPolynomial.X 1 ^ (A.cartan j i).natAbs

/-- Definitional unfolding of `cartanParameterMatrix A t`. -/
lemma cartanParameterMatrix_def [DecidableEq I] (A : TauCeti.SymmetrizableDatum I)
    (t : Matrix I I R) : cartanParameterMatrix A t = Matrix.of fun i j ↦
      if i = j then 0 else if A.cartan i j = 0 then MvPolynomial.C (t i j) else
        MvPolynomial.C (t i j) * MvPolynomial.X 0 ^ (A.cartan i j).natAbs +
          MvPolynomial.C (t j i) * MvPolynomial.X 1 ^ (A.cartan j i).natAbs := rfl

/-- Entry formula for `cartanParameterMatrix A t` at indices `(i, j)`. -/
@[simp, grind =] lemma cartanParameterMatrix_apply [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (t : Matrix I I R) (i j : I) :
    cartanParameterMatrix A t i j = if i = j then 0 else
      if A.cartan i j = 0 then MvPolynomial.C (t i j) else
        MvPolynomial.C (t i j) * MvPolynomial.X 0 ^ (A.cartan i j).natAbs +
          MvPolynomial.C (t j i) * MvPolynomial.X 1 ^ (A.cartan j i).natAbs := rfl

/-- Diagonal entries of `cartanParameterMatrix A t` vanish. -/
lemma cartanParameterMatrix_diag [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (t : Matrix I I R) (i : I) :
    cartanParameterMatrix A t i i = 0 := by simp [cartanParameterMatrix_apply]

/-- Whenever `t i j = t j i` for all `i ≠ j` with `A.cartan i j = 0`,
`PaperLib.QuiverHecke.cartanParameterMatrix A t` is a quiver Hecke parameter matrix. -/
theorem isParameterMatrix_cartanParameterMatrix [DecidableEq I] (A : TauCeti.SymmetrizableDatum I)
    (t : Matrix I I R) (ht : ∀ i j : I, i ≠ j → A.cartan i j = 0 → t i j = t j i) :
    NilHecke.IsParameterMatrix (varSwap R).toRingHom (cartanParameterMatrix A t) where
  diag_eq_zero := cartanParameterMatrix_diag A t
  apply_swap i j := by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      by_cases ha : A.cartan i j = 0
      · have haj := (A.zero_comm i j).mp ha
        simp [cartanParameterMatrix_apply, hij, hji, ha, haj, ht i j hij ha]
      · have haj := (A.zero_comm i j).not.mp ha
        simp [cartanParameterMatrix_apply, hij, hji, ha, haj, add_comm]

/-- For every symmetrizable generalized Cartan datum `A` and scalar matrix `t`,
`PaperLib.QuiverHecke.cartanParameterMatrix A t` is Cartan-homogeneous for `A`. -/
theorem isCartanHomogeneous_cartanParameterMatrix [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (t : Matrix I I R) :
    IsCartanHomogeneous A (cartanParameterMatrix A t) := by
  rw [isCartanHomogeneous_iff_isWeightedHomogeneous]; intro i j hij
  simp only [cartanParameterMatrix_apply, hij, ↓reduceIte]
  split_ifs with ha
  · rw [ha, Int.natAbs_zero, mul_zero]
    exact MvPolynomial.isWeightedHomogeneous_C (pairWeight A i j) (t i j)
  · have hsymm : 2 * A.symmetrizer j * (A.cartan j i).natAbs =
        2 * A.symmetrizer i * (A.cartan i j).natAbs := by
      have hi_abs := Int.ofNat_natAbs_of_nonpos (A.offDiag_nonpos i j hij)
      have hj_abs := Int.ofNat_natAbs_of_nonpos (A.offDiag_nonpos j i (Ne.symm hij))
      apply Int.ofNat.inj
      change ((2 * A.symmetrizer j * (A.cartan j i).natAbs : ℕ) : ℤ) =
        ((2 * A.symmetrizer i * (A.cartan i j).natAbs : ℕ) : ℤ)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hi_abs, hj_abs]
      have hs := A.symmetrizes i j
      calc 2 * (A.symmetrizer j : ℤ) * -A.cartan j i
        _ = -2 * ((A.symmetrizer j : ℤ) * A.cartan j i) := by ring
        _ = 2 * (A.symmetrizer i : ℤ) * -A.cartan i j := by rw [← hs]; ring
    have hterm (k : Fin 2) (c : R) (n d : ℕ) (hnd : n * pairWeight A i j k = d) :
        MvPolynomial.IsWeightedHomogeneous (pairWeight A i j)
          (MvPolynomial.C c * MvPolynomial.X k ^ n) d := by
      rw [MvPolynomial.C_mul', MvPolynomial.X_pow_eq_monomial]
      refine (MvPolynomial.weightedHomogeneousSubmodule R (pairWeight A i j) d).smul_mem c ?_
      exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _
        ((Finsupp.weight_single (pairWeight A i j) k n).trans hnd)
    exact (hterm 0 (t i j) _ _ (mul_comm _ _)).add
      (hterm 1 (t j i) _ _ ((mul_comm _ _).trans hsymm))

/-- Symmetrizable Cartan datum of finite type `A₂` on `Fin 2` (`CartanMatrix.A 2`, `d = (1, 1)`). -/
@[expose] def typeA2Symmetrizable : TauCeti.SymmetrizableDatum (Fin 2) where
  cartan := CartanMatrix.A 2
  diag i := congrFun (CartanMatrix.A_diag 2) i
  offDiag_nonpos := CartanMatrix.A_apply_le_zero_of_ne 2
  zero_comm i j := by fin_cases i <;> fin_cases j <;> simp [CartanMatrix.A]
  symmetrizer _ := 1
  symmetrizer_pos _ := Nat.one_pos
  symmetrizes i j := by fin_cases i <;> fin_cases j <;> simp [CartanMatrix.A]

/-- The Cartan matrix of `typeA2Symmetrizable` is `CartanMatrix.A 2`. -/
lemma typeA2Symmetrizable_cartan : typeA2Symmetrizable.cartan = CartanMatrix.A 2 := rfl

/-- The symmetrizer of `typeA2Symmetrizable` is identically `1`. -/
@[simp, grind =] lemma typeA2Symmetrizable_symmetrizer (i : Fin 2) :
    typeA2Symmetrizable.symmetrizer i = 1 := rfl

variable (R) in
/-- Standard type `A₂` quiver Hecke parameter matrix over `R` with off-diagonal `X 0 + X 1`. -/
@[expose] noncomputable def typeA2ParameterMatrix :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) R) :=
  cartanParameterMatrix typeA2Symmetrizable (Matrix.of fun _ _ ↦ (1 : R))

variable (R) in
/-- Definitional unfolding of `typeA2ParameterMatrix R`. -/
lemma typeA2ParameterMatrix_def :
    typeA2ParameterMatrix R =
      cartanParameterMatrix typeA2Symmetrizable (Matrix.of fun _ _ ↦ (1 : R)) := rfl

/-- The `(0, 1)` entry of `typeA2ParameterMatrix R` is `X 0 + X 1`. -/
@[simp, grind =] lemma typeA2ParameterMatrix_zero_one :
    typeA2ParameterMatrix R 0 1 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [typeA2ParameterMatrix_def, typeA2Symmetrizable_cartan, CartanMatrix.A]

/-- `PaperLib.QuiverHecke.typeA2ParameterMatrix R` is a quiver Hecke parameter matrix over `R`. -/
theorem isParameterMatrix_typeA2ParameterMatrix :
    NilHecke.IsParameterMatrix (varSwap R).toRingHom (typeA2ParameterMatrix R) :=
  isParameterMatrix_cartanParameterMatrix typeA2Symmetrizable _ fun _ _ _ _ ↦ rfl

/-- `PaperLib.QuiverHecke.typeA2ParameterMatrix R` is Cartan-homogeneous for
`PaperLib.QuiverHecke.typeA2Symmetrizable`. -/
theorem isCartanHomogeneous_typeA2ParameterMatrix :
    IsCartanHomogeneous typeA2Symmetrizable (typeA2ParameterMatrix R) :=
  isCartanHomogeneous_cartanParameterMatrix typeA2Symmetrizable _

/-- Over `[Nontrivial R]`, `typeA2ParameterMatrix R` is nonzero. -/
theorem typeA2ParameterMatrix_ne_zero [Nontrivial R] : typeA2ParameterMatrix R ≠ 0 := fun h ↦ by
  have h01 : typeA2ParameterMatrix R 0 1 = 0 := by rw [h]; rfl
  have hev := congrArg (MvPolynomial.eval (Fin.cons (1 : R) (Fin.cons 0 finZeroElim)))
    ((typeA2ParameterMatrix_zero_one (R := R)).symm.trans h01)
  simp at hev

/-- Over `[Nontrivial R]`, `1` is not a quiver Hecke parameter matrix (`1 0 0 = 1 ≠ 0`). -/
theorem not_isParameterMatrix_one [Nontrivial R] :
    ¬NilHecke.IsParameterMatrix (varSwap R).toRingHom
      (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) R)) :=
  fun h ↦ one_ne_zero (h.diag_eq_zero 0)

/-- Over `[Nontrivial R]`, the off-diagonal constant-`1` parameter matrix is not Cartan-homogeneous
for `typeA2Symmetrizable` (weighted degree `0 ≠ 2`). -/
theorem not_isCartanHomogeneous_typeA2_const [Nontrivial R] :
    ¬IsCartanHomogeneous typeA2Symmetrizable
      (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else (1 : MvPolynomial (Fin 2) R)) := by
  intro h
  have hdeg := h.homogeneous_offDiag 0 1 Fin.zero_ne_one 0 (by simp)
  simp [typeA2Symmetrizable_cartan, CartanMatrix.A] at hdeg

end StandardCartanMatrix

section Embeddings

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- Inclusion `MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R` (`X 0 ↦ X 0`, `X 1 ↦ X 1`). -/
@[expose] noncomputable def embed01 : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.rename (Fin.cons 0 (Fin.cons 1 finZeroElim))

variable (R) in
/-- Definitional unfolding of `embed01 R`. -/
lemma embed01_def : embed01 R = MvPolynomial.rename (Fin.cons 0 (Fin.cons 1 finZeroElim)) := rfl

/-- `embed01 R` sends `X 0` to `X 0`. -/
@[simp, grind =] lemma embed01_X_zero : embed01 R (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [embed01_def]

/-- `embed01 R` sends `X 1` to `X 1`. -/
@[simp, grind =] lemma embed01_X_one : embed01 R (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [embed01_def]

/-- `embed01 R` fixes constant polynomials `MvPolynomial.C r`. -/
@[grind =] lemma embed01_C (r : R) : embed01 R (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [embed01_def]

variable (R) in
/-- Inclusion `MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R` (`X 0 ↦ X 2`, `X 1 ↦ X 1`). -/
@[expose] noncomputable def embed21 : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.rename (Fin.cons 2 (Fin.cons 1 finZeroElim))

variable (R) in
/-- Definitional unfolding of `embed21 R`. -/
lemma embed21_def : embed21 R = MvPolynomial.rename (Fin.cons 2 (Fin.cons 1 finZeroElim)) := rfl

/-- `embed21 R` sends `X 0` to `X 2`. -/
@[simp, grind =] lemma embed21_X_zero : embed21 R (MvPolynomial.X 0) = MvPolynomial.X 2 := by
  simp [embed21_def]

/-- `embed21 R` sends `X 1` to `X 1`. -/
@[simp, grind =] lemma embed21_X_one : embed21 R (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [embed21_def]

/-- `embed21 R` fixes constant polynomials `MvPolynomial.C r`. -/
@[grind =] lemma embed21_C (r : R) : embed21 R (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [embed21_def]

/-- Swapping outer variables `0` and `2` sends `embed01 R P` to `embed21 R P`. -/
@[simp, grind =] lemma rename_swap_zero_two_embed01 (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) (embed01 R P) = embed21 R P := by
  have hfun : (Equiv.swap (0 : Fin 3) 2) ∘ Fin.cons 0 (Fin.cons 1 finZeroElim) =
      Fin.cons 2 (Fin.cons 1 finZeroElim) := by funext i; fin_cases i <;> decide
  rw [embed01_def, embed21_def, MvPolynomial.rename_rename, hfun]

/-- Swapping outer variables `0` and `2` sends `embed21 R P` to `embed01 R P`. -/
@[simp, grind =] lemma rename_swap_zero_two_embed21 (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) (embed21 R P) = embed01 R P := by
  have hfun : (Equiv.swap (0 : Fin 3) 2) ∘ Fin.cons 2 (Fin.cons 1 finZeroElim) =
      Fin.cons 0 (Fin.cons 1 finZeroElim) := by funext i; fin_cases i <;> decide
  rw [embed01_def, embed21_def, MvPolynomial.rename_rename, hfun]

end Embeddings

section KLRBraidDiff

variable {I R : Type*} [CommRing R]

private lemma isLeftRegular_X_zero_sub_X_two :
    IsLeftRegular (MvPolynomial.X 0 - MvPolynomial.X 2 : MvPolynomial (Fin 3) R) := by
  intro f g hfg
  apply (MvPolynomial.finSuccEquiv R 2).injective
  have hmap : MvPolynomial.finSuccEquiv R 2 ((MvPolynomial.X 0 - MvPolynomial.X 2) * f) =
      MvPolynomial.finSuccEquiv R 2 ((MvPolynomial.X 0 - MvPolynomial.X 2) * g) := congrArg _ hfg
  have h2 : MvPolynomial.finSuccEquiv R 2 (MvPolynomial.X (2 : Fin 3)) =
      Polynomial.C (MvPolynomial.X (1 : Fin 2)) :=
    MvPolynomial.finSuccEquiv_X_succ (j := (1 : Fin 2))
  simp only [map_mul, map_sub, MvPolynomial.finSuccEquiv_X_zero, h2] at hmap
  exact (Polynomial.monic_X_sub_C (MvPolynomial.X (1 : Fin 2))).isRegular.left hmap

private lemma geom_sub_telescoping {A : Type*} [CommRing A] (u w : A) (p : ℕ) :
    (u - w) * (∑ k ∈ Finset.range p, u ^ k * w ^ (p - 1 - k)) = u ^ p - w ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hsum : ∑ k ∈ Finset.range p, u ^ k * w ^ (p - k) =
        (∑ k ∈ Finset.range p, u ^ k * w ^ (p - 1 - k)) * w := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsub : p - k = (p - 1 - k) + 1 := by rw [Finset.mem_range] at hk; omega
      rw [hsub, pow_succ, mul_assoc]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [hsum, ← mul_assoc, ih]; ring

/-- Three-variable KLR braid divided-difference operator
`MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 3) R`, sending `X 0 ^ p * X 1 ^ q` to
`(∑_{k < p} X 0 ^ k * X 2 ^ (p - 1 - k)) * X 1 ^ q`. -/
@[expose] noncomputable def klrBraidDiff : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 3) R :=
  (MvPolynomial.basisMonomials (Fin 2) R).constr R fun m ↦
    (∑ k ∈ Finset.range (m 0), MvPolynomial.X 0 ^ k * MvPolynomial.X 2 ^ (m 0 - 1 - k)) *
      MvPolynomial.X 1 ^ m 1

/-- Definitional unfolding of `klrBraidDiff` as a linear map on the monomial basis. -/
lemma klrBraidDiff_def :
    (klrBraidDiff : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 3) R) =
      (MvPolynomial.basisMonomials (Fin 2) R).constr R fun m ↦
        (∑ k ∈ Finset.range (m 0), MvPolynomial.X 0 ^ k * MvPolynomial.X 2 ^ (m 0 - 1 - k)) *
          MvPolynomial.X 1 ^ m 1 := rfl

/-- Entrywise three-variable KLR braid divided-difference matrix `Q.map klrBraidDiff`. -/
@[expose] noncomputable def braidDiffMatrix (Q : Matrix I I (MvPolynomial (Fin 2) R)) :
    Matrix I I (MvPolynomial (Fin 3) R) := Q.map klrBraidDiff

/-- Definitional unfolding of `braidDiffMatrix Q` as `Q.map klrBraidDiff`. -/
lemma braidDiffMatrix_def (Q : Matrix I I (MvPolynomial (Fin 2) R)) :
    braidDiffMatrix Q = Q.map klrBraidDiff := rfl

/-- Entry formula `(braidDiffMatrix Q) i j = klrBraidDiff (Q i j)`. -/
@[simp, grind =] lemma braidDiffMatrix_apply (Q : Matrix I I (MvPolynomial (Fin 2) R)) (i j : I) :
    braidDiffMatrix Q i j = klrBraidDiff (Q i j) := rfl

/-- Monomial expansion formula for `PaperLib.QuiverHecke.klrBraidDiff`. -/
@[simp, grind =] theorem klrBraidDiff_monomial (m : Fin 2 →₀ ℕ) (r : R) :
    klrBraidDiff (MvPolynomial.monomial m r) = MvPolynomial.C r *
      ((∑ k ∈ Finset.range (m 0), MvPolynomial.X 0 ^ k * MvPolynomial.X 2 ^ (m 0 - 1 - k)) *
        MvPolynomial.X 1 ^ m 1) := by
  rw [show MvPolynomial.monomial m r = r • MvPolynomial.basisMonomials (Fin 2) R m by
    simp [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial],
    map_smul, klrBraidDiff_def, Module.Basis.constr_basis, Algebra.smul_def,
    MvPolynomial.algebraMap_eq]

/-- `klrBraidDiff` annihilates constant polynomials `MvPolynomial.C r`. -/
@[simp, grind =] lemma klrBraidDiff_C (r : R) :
    klrBraidDiff (MvPolynomial.C r : MvPolynomial (Fin 2) R) = 0 := by
  rw [MvPolynomial.C_apply, klrBraidDiff_monomial]; simp

/-- `klrBraidDiff` annihilates `1`. -/
@[simp, grind =] lemma klrBraidDiff_one : klrBraidDiff (1 : MvPolynomial (Fin 2) R) = 0 := by
  rw [← MvPolynomial.C_1, klrBraidDiff_C]

/-- `klrBraidDiff` maps the first indeterminate `X 0` to `1`. -/
@[simp, grind =] lemma klrBraidDiff_X_zero :
    klrBraidDiff (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = 1 := by
  rw [MvPolynomial.X, klrBraidDiff_monomial]; simp

/-- `klrBraidDiff` annihilates the second indeterminate `X 1`. -/
@[simp, grind =] lemma klrBraidDiff_X_one :
    klrBraidDiff (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = 0 := by
  rw [MvPolynomial.X, klrBraidDiff_monomial]; simp

/-- Geometric-sum formula for `PaperLib.QuiverHecke.klrBraidDiff` on `X 0 ^ p * X 1 ^ q`. -/
theorem klrBraidDiff_X_pow_mul_X_pow (p q : ℕ) :
    klrBraidDiff (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ q : MvPolynomial (Fin 2) R) =
      (∑ k ∈ Finset.range p, MvPolynomial.X 0 ^ k * MvPolynomial.X 2 ^ (p - 1 - k)) *
        MvPolynomial.X 1 ^ q := by
  have hmon : (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ q : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (Finsupp.single 0 p + Finsupp.single 1 q) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmon, klrBraidDiff_monomial]; simp

/-- Defining divided-difference identity `(X 0 - X 2) * klrBraidDiff P = embed01 R P - embed21 R P`
in `MvPolynomial (Fin 3) R`. -/
@[simp, grind =] theorem mul_klrBraidDiff (P : MvPolynomial (Fin 2) R) :
    (MvPolynomial.X 0 - MvPolynomial.X 2) * klrBraidDiff P = embed01 R P - embed21 R P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    have hm : MvPolynomial.monomial m r =
        MvPolynomial.C r * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1) := by
      have hdom : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) :=
        Finsupp.ext fun i ↦ by fin_cases i <;> simp
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one, ← hdom]
    have he01 : embed01 R (MvPolynomial.monomial m r) = MvPolynomial.C r *
        (MvPolynomial.X (0 : Fin 3) ^ m 0 * MvPolynomial.X (1 : Fin 3) ^ m 1) := by
      rw [hm, map_mul, map_mul, map_pow, map_pow, embed01_C, embed01_X_zero, embed01_X_one]
    have he21 : embed21 R (MvPolynomial.monomial m r) = MvPolynomial.C r *
        (MvPolynomial.X (2 : Fin 3) ^ m 0 * MvPolynomial.X (1 : Fin 3) ^ m 1) := by
      rw [hm, map_mul, map_mul, map_pow, map_pow, embed21_C, embed21_X_zero, embed21_X_one]
    rw [klrBraidDiff_monomial, he01, he21, ← mul_assoc,
      mul_comm (MvPolynomial.X (0 : Fin 3) - MvPolynomial.X (2 : Fin 3)), mul_assoc,
      ← mul_assoc (MvPolynomial.X (0 : Fin 3) - MvPolynomial.X (2 : Fin 3)), geom_sub_telescoping]
    ring
  | add p q hp hq => rw [map_add, mul_add, hp, hq, map_add, map_add]; ring

/-- Uniqueness characterization of `PaperLib.QuiverHecke.klrBraidDiff P` by `(X 0 - X 2) * F`. -/
theorem klrBraidDiff_eq_iff (P : MvPolynomial (Fin 2) R) (F : MvPolynomial (Fin 3) R) :
    klrBraidDiff P = F ↔ (MvPolynomial.X 0 - MvPolynomial.X 2) * F = embed01 R P - embed21 R P :=
  ⟨by rintro rfl; exact mul_klrBraidDiff P,
    fun hF ↦ isLeftRegular_X_zero_sub_X_two ((mul_klrBraidDiff P).trans hF.symm)⟩

/-- Outer-variable symmetry `s_{0, 2}(klrBraidDiff P) = klrBraidDiff P` under `Equiv.swap 0 2`. -/
@[simp, grind =] theorem rename_swap_zero_two_klrBraidDiff (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) (klrBraidDiff P) = klrBraidDiff P := by
  symm; rw [klrBraidDiff_eq_iff]
  have hmul := congrArg (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2)) (mul_klrBraidDiff P)
  simp only [map_mul, map_sub, MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
    rename_swap_zero_two_embed01, rename_swap_zero_two_embed21] at hmul
  calc (MvPolynomial.X (0 : Fin 3) - MvPolynomial.X 2) *
        MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) (klrBraidDiff P)
    _ = -((MvPolynomial.X (2 : Fin 3) - MvPolynomial.X 0) *
        MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) (klrBraidDiff P)) := by ring
    _ = embed01 R P - embed21 R P := by rw [hmul]; ring

/-- Diagonal vanishing `braidDiffMatrix Q i i = 0` for any quiver Hecke parameter matrix `Q`. -/
@[grind =] theorem braidDiffMatrix_diag (Q : Matrix I I (MvPolynomial (Fin 2) R))
    [NilHecke.IsParameterMatrix (varSwap R).toRingHom Q] (i : I) : braidDiffMatrix Q i i = 0 := by
  rw [braidDiffMatrix_apply, NilHecke.IsParameterMatrix.apply_self (varSwap R).toRingHom Q i,
    map_zero]

/-- If `Q` is Cartan-homogeneous for `A` and `i ≠ j` satisfy `A.cartan i j = 0`, then `Q i j` is a
constant scalar polynomial `MvPolynomial.C c`. -/
theorem exists_eq_C_of_cartan_eq_zero (A : TauCeti.SymmetrizableDatum I)
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) [IsCartanHomogeneous A Q] {i j : I} (hij : i ≠ j)
    (ha : A.cartan i j = 0) : ∃ c : R, Q i j = MvPolynomial.C c := by
  refine ⟨(Q i j).coeff 0, MvPolynomial.ext _ _ fun m ↦ ?_⟩
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hm0 h0.symm)]
    by_contra hne
    have hw := (isCartanHomogeneous_iff_isWeightedHomogeneous A Q).mp ‹_› i j hij hne
    rw [ha, Int.natAbs_zero, mul_zero, weight_pairWeight, add_eq_zero] at hw
    have hm_zero_0 :=
      (mul_eq_zero.mp hw.1).resolve_left (mul_ne_zero two_ne_zero (A.symmetrizer_ne_zero i))
    have hm_zero_1 :=
      (mul_eq_zero.mp hw.2).resolve_left (mul_ne_zero two_ne_zero (A.symmetrizer_ne_zero j))
    apply hm0; refine Finsupp.ext fun x ↦ ?_
    fin_cases x
    · exact hm_zero_0
    · exact hm_zero_1

/-- If `Q` is Cartan-homogeneous for `A` and `i ≠ j` satisfy `A.cartan i j = 0`, then
`braidDiffMatrix Q i j = 0`. -/
theorem braidDiffMatrix_eq_zero_of_cartan_eq_zero (A : TauCeti.SymmetrizableDatum I)
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) [IsCartanHomogeneous A Q] {i j : I} (hij : i ≠ j)
    (ha : A.cartan i j = 0) : braidDiffMatrix Q i j = 0 := by
  obtain ⟨c, hc⟩ := exists_eq_C_of_cartan_eq_zero A Q hij ha
  rw [braidDiffMatrix_apply, hc, klrBraidDiff_C]

private lemma single_triple_eq {S : Type*} [CommSemiring S] (p q r : ℕ) :
    (MvPolynomial.X 0 ^ p * MvPolynomial.X 2 ^ r * MvPolynomial.X 1 ^ q :
        MvPolynomial (Fin 3) S) =
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 3) p + Finsupp.single 1 q + Finsupp.single 2 r) 1 := by
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  refine congrArg (fun d : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial d (1 : S)) (Finsupp.ext fun x ↦ ?_)
  fin_cases x <;> simp [add_comm, add_left_comm, add_assoc]

/-- Integer weighted degree identity on the support of `braidDiffMatrix Q i j` for any
Cartan-homogeneous matrix `Q` and `i ≠ j`: every `m ∈ (braidDiffMatrix Q i j).support` satisfies
`2 d_i m_0 + 2 d_j m_1 + 2 d_i m_2 = -2 d_i a_{i, j} - 2 d_i`. -/
theorem braidDiffMatrix_support_degree (A : TauCeti.SymmetrizableDatum I)
    (Q : Matrix I I (MvPolynomial (Fin 2) R)) [IsCartanHomogeneous A Q] {i j : I} (hij : i ≠ j)
    {m : Fin 3 →₀ ℕ} (hm : m ∈ (braidDiffMatrix Q i j).support) :
    (2 * (A.symmetrizer i : ℤ)) * (m 0 : ℤ) + (2 * (A.symmetrizer j : ℤ)) * (m 1 : ℤ) +
        (2 * (A.symmetrizer i : ℤ)) * (m 2 : ℤ) =
      -2 * (A.symmetrizer i : ℤ) * A.cartan i j - 2 * (A.symmetrizer i : ℤ) := by
  have hexp : klrBraidDiff (Q i j) =
      ∑ d ∈ (Q i j).support, klrBraidDiff (MvPolynomial.monomial d ((Q i j).coeff d)) := by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff (Q i j)]
    rw [map_sum]
  have hmem : m ∈ (∑ d ∈ (Q i j).support,
      klrBraidDiff (MvPolynomial.monomial d ((Q i j).coeff d))).support := by
    rwa [← hexp, ← braidDiffMatrix_apply]
  obtain ⟨d, hd, hmd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hmem)
  have hdeg := IsCartanHomogeneous.homogeneous_offDiag (A := A) (Q := Q) i j hij d hd
  have hmon : klrBraidDiff (MvPolynomial.monomial d ((Q i j).coeff d)) =
      ∑ k ∈ Finset.range (d 0),
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 3) k + Finsupp.single 1 (d 1) +
            Finsupp.single 2 (d 0 - 1 - k)) ((Q i j).coeff d) := by
    rw [show MvPolynomial.monomial d ((Q i j).coeff d) =
        (Q i j).coeff d • MvPolynomial.basisMonomials (Fin 2) R d by
      simp [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial],
      map_smul, klrBraidDiff_def, Module.Basis.constr_basis, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [single_triple_eq, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon] at hmd
  obtain ⟨k, hk, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hmd)
  have hmeq : m = Finsupp.single (0 : Fin 3) k + Finsupp.single 1 (d 1) +
      Finsupp.single 2 (d 0 - 1 - k) := by
    classical exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmk)
  have hkr : (k : ℤ) + ((d 0 - 1 - k : ℕ) : ℤ) = (d 0 : ℤ) - 1 := by
    rw [Finset.mem_range] at hk; omega
  have hm0 : m 0 = k := by rw [hmeq]; simp
  have hm1 : m 1 = d 1 := by rw [hmeq]; simp
  have hm2 : m 2 = d 0 - 1 - k := by rw [hmeq]; simp
  rw [hm0, hm1, hm2, ← hdeg]
  calc (2 * (A.symmetrizer i : ℤ)) * (k : ℤ) + (2 * (A.symmetrizer j : ℤ)) * (d 1 : ℤ) +
        (2 * (A.symmetrizer i : ℤ)) * ((d 0 - 1 - k : ℕ) : ℤ)
    _ = (2 * (A.symmetrizer i : ℤ)) * ((k : ℤ) + ((d 0 - 1 - k : ℕ) : ℤ)) +
        (2 * (A.symmetrizer j : ℤ)) * (d 1 : ℤ) := by ring
    _ = (2 * (A.symmetrizer i : ℤ)) * (d 0 : ℤ) + (2 * (A.symmetrizer j : ℤ)) * (d 1 : ℤ) -
        2 * (A.symmetrizer i : ℤ) := by rw [hkr]; ring

end KLRBraidDiff

section EvalSemiring

variable {I R B C : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]

/-- Ordered monomial evaluation `MvPolynomial (Fin 2) R →ₗ[R] B` (`u^p v^q ↦ b₁^p b₂^q`). -/
@[expose] noncomputable def evalPair (b₁ b₂ : B) : MvPolynomial (Fin 2) R →ₗ[R] B :=
  (MvPolynomial.basisMonomials (Fin 2) R).constr B fun m ↦ b₁ ^ m 0 * b₂ ^ m 1

/-- Definitional unfolding of `evalPair b₁ b₂` on the monomial basis. -/
lemma evalPair_def (b₁ b₂ : B) : (evalPair b₁ b₂ : MvPolynomial (Fin 2) R →ₗ[R] B) =
    (MvPolynomial.basisMonomials (Fin 2) R).constr B fun m ↦ b₁ ^ m 0 * b₂ ^ m 1 := rfl

/-- Evaluation of a bivariate monomial under `evalPair b₁ b₂`. -/
@[simp, grind =] lemma evalPair_monomial (b₁ b₂ : B) (m : Fin 2 →₀ ℕ) (r : R) :
    evalPair b₁ b₂ (MvPolynomial.monomial m r) = r • (b₁ ^ m 0 * b₂ ^ m 1) := by
  rw [show MvPolynomial.monomial m r = r • MvPolynomial.basisMonomials (Fin 2) R m by
    simp [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial],
    map_smul, evalPair_def, Module.Basis.constr_basis]

/-- Evaluation of a constant polynomial under `evalPair b₁ b₂`. -/
@[simp, grind =] lemma evalPair_C (b₁ b₂ : B) (r : R) :
    evalPair b₁ b₂ (MvPolynomial.C r) = algebraMap R B r := by
  rw [MvPolynomial.C_apply, evalPair_monomial]; simp [Algebra.smul_def]

/-- `evalPair b₁ b₂` maps `1` to `1`. -/
@[simp, grind =] lemma evalPair_one (b₁ b₂ : B) :
    evalPair b₁ b₂ (1 : MvPolynomial (Fin 2) R) = 1 := by
  rw [← MvPolynomial.C_1, evalPair_C, map_one]

/-- `evalPair b₁ b₂` maps `X 0` to `b₁`. -/
@[simp, grind =] lemma evalPair_X_zero (b₁ b₂ : B) :
    evalPair b₁ b₂ (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = b₁ := by
  rw [MvPolynomial.X, evalPair_monomial]; simp

/-- `evalPair b₁ b₂` maps `X 1` to `b₂`. -/
@[simp, grind =] lemma evalPair_X_one (b₁ b₂ : B) :
    evalPair b₁ b₂ (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = b₂ := by
  rw [MvPolynomial.X, evalPair_monomial]; simp

/-- Ordered evaluation `MvPolynomial (Fin 3) R →ₗ[R] B` (`u^p v^q w^r ↦ b₁^p b₂^q b₃^r`). -/
@[expose] noncomputable def evalTriple (b₁ b₂ b₃ : B) : MvPolynomial (Fin 3) R →ₗ[R] B :=
  (MvPolynomial.basisMonomials (Fin 3) R).constr B fun m ↦ b₁ ^ m 0 * b₂ ^ m 1 * b₃ ^ m 2

/-- Definitional unfolding of `evalTriple b₁ b₂ b₃` on the monomial basis. -/
lemma evalTriple_def (b₁ b₂ b₃ : B) : (evalTriple b₁ b₂ b₃ : MvPolynomial (Fin 3) R →ₗ[R] B) =
    (MvPolynomial.basisMonomials (Fin 3) R).constr B fun m ↦ b₁ ^ m 0 * b₂ ^ m 1 * b₃ ^ m 2 := rfl

/-- Evaluation of a trivariate monomial under `evalTriple b₁ b₂ b₃`. -/
@[simp, grind =] lemma evalTriple_monomial (b₁ b₂ b₃ : B) (m : Fin 3 →₀ ℕ) (r : R) :
    evalTriple b₁ b₂ b₃ (MvPolynomial.monomial m r) = r • (b₁ ^ m 0 * b₂ ^ m 1 * b₃ ^ m 2) := by
  rw [show MvPolynomial.monomial m r = r • MvPolynomial.basisMonomials (Fin 3) R m by
    simp [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial],
    map_smul, evalTriple_def, Module.Basis.constr_basis]

/-- Evaluation of a constant polynomial under `evalTriple b₁ b₂ b₃`. -/
@[simp, grind =] lemma evalTriple_C (b₁ b₂ b₃ : B) (r : R) :
    evalTriple b₁ b₂ b₃ (MvPolynomial.C r) = algebraMap R B r := by
  rw [MvPolynomial.C_apply, evalTriple_monomial]; simp [Algebra.smul_def]

/-- `evalTriple b₁ b₂ b₃` maps `1` to `1`. -/
@[simp, grind =] lemma evalTriple_one (b₁ b₂ b₃ : B) :
    evalTriple b₁ b₂ b₃ (1 : MvPolynomial (Fin 3) R) = 1 := by
  rw [← MvPolynomial.C_1, evalTriple_C, map_one]

/-- `evalTriple b₁ b₂ b₃` maps `X 0` to `b₁`. -/
@[simp, grind =] lemma evalTriple_X_zero (b₁ b₂ b₃ : B) :
    evalTriple b₁ b₂ b₃ (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) = b₁ := by
  rw [MvPolynomial.X, evalTriple_monomial]; simp

/-- `evalTriple b₁ b₂ b₃` maps `X 1` to `b₂`. -/
@[simp, grind =] lemma evalTriple_X_one (b₁ b₂ b₃ : B) :
    evalTriple b₁ b₂ b₃ (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) = b₂ := by
  rw [MvPolynomial.X, evalTriple_monomial]; simp

/-- `evalTriple b₁ b₂ b₃` maps `X 2` to `b₃`. -/
@[simp, grind =] lemma evalTriple_X_two (b₁ b₂ b₃ : B) :
    evalTriple b₁ b₂ b₃ (MvPolynomial.X 2 : MvPolynomial (Fin 3) R) = b₃ := by
  rw [MvPolynomial.X, evalTriple_monomial]; simp

/-- Compatibility of `evalPair` with `R`-algebra homomorphisms. -/
@[simp, grind =] theorem map_evalPair (φ : B →ₐ[R] C) (b₁ b₂ : B)
    (P : MvPolynomial (Fin 2) R) : φ (evalPair b₁ b₂ P) = evalPair (φ b₁) (φ b₂) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m r => rw [evalPair_monomial, evalPair_monomial, map_smul, map_mul, map_pow, map_pow]
  | add _ _ hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- Compatibility of `evalTriple` with `R`-algebra homomorphisms. -/
@[simp, grind =] theorem map_evalTriple (φ : B →ₐ[R] C) (b₁ b₂ b₃ : B)
    (F : MvPolynomial (Fin 3) R) :
    φ (evalTriple b₁ b₂ b₃ F) = evalTriple (φ b₁) (φ b₂) (φ b₃) F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [evalTriple_monomial, evalTriple_monomial, map_smul, map_mul, map_mul, map_pow, map_pow,
      map_pow]
  | add _ _ hp hq => rw [map_add, map_add, map_add, hp, hq]

private lemma commute_triple_reverse {b₁ b₂ b₃ : B} (h₁₂ : Commute b₁ b₂) (h₁₃ : Commute b₁ b₃)
    (h₂₃ : Commute b₂ b₃) (p q r : ℕ) :
    b₁ ^ p * b₂ ^ q * b₃ ^ r = b₃ ^ r * b₂ ^ q * b₁ ^ p := by
  calc b₁ ^ p * b₂ ^ q * b₃ ^ r
    _ = b₂ ^ q * (b₁ ^ p * b₃ ^ r) := by rw [(h₁₂.pow_pow p q).eq, mul_assoc]
    _ = (b₂ ^ q * b₃ ^ r) * b₁ ^ p := by rw [(h₁₃.pow_pow p r).eq, mul_assoc]
    _ = b₃ ^ r * b₂ ^ q * b₁ ^ p := by rw [(h₂₃.pow_pow q r).eq]

/-- Under `Commute b₁ b₂`, `MulOpposite.op` commutes with `PaperLib.QuiverHecke.evalPair`. -/
theorem op_evalPair_of_commute {b₁ b₂ : B} (h : Commute b₁ b₂)
    (P : MvPolynomial (Fin 2) R) :
    MulOpposite.op (evalPair b₁ b₂ P) = evalPair (MulOpposite.op b₁) (MulOpposite.op b₂) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [evalPair_monomial, evalPair_monomial, MulOpposite.op_smul,
      (h.pow_pow (m 0) (m 1)).eq, MulOpposite.op_mul, MulOpposite.op_pow, MulOpposite.op_pow]
  | add p q hp hq => rw [map_add, map_add, MulOpposite.op_add, hp, hq]

/-- Under pairwise commutativity of `b₁, b₂, b₃`, `MulOpposite.op` commutes with
`PaperLib.QuiverHecke.evalTriple`. -/
theorem op_evalTriple_of_commute {b₁ b₂ b₃ : B} (h₁₂ : Commute b₁ b₂)
    (h₁₃ : Commute b₁ b₃) (h₂₃ : Commute b₂ b₃) (F : MvPolynomial (Fin 3) R) :
    MulOpposite.op (evalTriple b₁ b₂ b₃ F) =
      evalTriple (MulOpposite.op b₁) (MulOpposite.op b₂) (MulOpposite.op b₃) F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [evalTriple_monomial, evalTriple_monomial, MulOpposite.op_smul]
    congr 1
    rw [commute_triple_reverse h₁₂ h₁₃ h₂₃, mul_assoc, MulOpposite.op_mul, MulOpposite.op_mul,
      MulOpposite.op_pow, MulOpposite.op_pow, MulOpposite.op_pow, mul_assoc]
  | add p q hp hq => rw [map_add, map_add, MulOpposite.op_add, hp, hq]

/-- If `e ∈ B` commutes with `b₁` and `b₂`, then `e` commutes with `evalPair b₁ b₂ P`. -/
theorem commute_evalPair_right {e b₁ b₂ : B} (h₁ : Commute e b₁) (h₂ : Commute e b₂)
    (P : MvPolynomial (Fin 2) R) : Commute e (evalPair b₁ b₂ P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [evalPair_monomial]
    exact ((h₁.pow_right (m 0)).mul_right (h₂.pow_right (m 1))).smul_right r
  | add p q hp hq => rw [map_add]; exact hp.add_right hq

/-- If `e ∈ B` commutes with `b₁, b₂, b₃`, then `e` commutes with `evalTriple b₁ b₂ b₃ F`. -/
theorem commute_evalTriple_right {e b₁ b₂ b₃ : B} (h₁ : Commute e b₁) (h₂ : Commute e b₂)
    (h₃ : Commute e b₃) (F : MvPolynomial (Fin 3) R) : Commute e (evalTriple b₁ b₂ b₃ F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [evalTriple_monomial]
    exact (((h₁.pow_right (m 0)).mul_right (h₂.pow_right (m 1))).mul_right
      (h₃.pow_right (m 2))).smul_right r
  | add p q hp hq => rw [map_add]; exact hp.add_right hq

/-- Multiplicativity of `PaperLib.QuiverHecke.evalPair b₁ b₂` when `Commute b₁ b₂`. -/
theorem evalPair_mul_of_commute {b₁ b₂ : B} (h : Commute b₁ b₂)
    (P₁ P₂ : MvPolynomial (Fin 2) R) :
    evalPair b₁ b₂ (P₁ * P₂) = evalPair b₁ b₂ P₁ * evalPair b₁ b₂ P₂ := by
  induction P₁ using MvPolynomial.induction_on' with
  | monomial m₁ r₁ =>
    induction P₂ using MvPolynomial.induction_on' with
    | monomial m₂ r₂ =>
      rw [MvPolynomial.monomial_mul_monomial, evalPair_monomial, evalPair_monomial,
        evalPair_monomial, mul_smul, smul_mul_assoc, mul_smul_comm]
      congr 2; simp only [Finsupp.add_apply, pow_add]
      calc b₁ ^ m₁ 0 * b₁ ^ m₂ 0 * (b₂ ^ m₁ 1 * b₂ ^ m₂ 1)
        _ = b₁ ^ m₁ 0 * (b₁ ^ m₂ 0 * b₂ ^ m₁ 1) * b₂ ^ m₂ 1 := by simp only [mul_assoc]
        _ = (b₁ ^ m₁ 0 * b₂ ^ m₁ 1) * (b₁ ^ m₂ 0 * b₂ ^ m₂ 1) := by
          rw [(h.pow_pow (m₂ 0) (m₁ 1)).eq]; simp only [mul_assoc]
    | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]

/-- Evaluating `varSwap R P` at commuting `(b₁, b₂)` equals evaluating `P` at `(b₂, b₁)`. -/
theorem evalPair_varSwap_of_commute {b₁ b₂ : B} (h : Commute b₁ b₂)
    (P : MvPolynomial (Fin 2) R) : evalPair b₁ b₂ (varSwap R P) = evalPair b₂ b₁ P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [varSwap_monomial, evalPair_monomial, evalPair_monomial]
    simp only [Finsupp.equivMapDomain_apply, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    rw [(h.pow_pow (m 1) (m 0)).eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- For every quiver Hecke parameter matrix `Q` and commuting `b₁, b₂ ∈ B`,
`evalPair b₁ b₂ (Q j i) = evalPair b₂ b₁ (Q i j)`. -/
theorem evalPair_parameterMatrix_swap (Q : Matrix I I (MvPolynomial (Fin 2) R))
    [NilHecke.IsParameterMatrix (varSwap R).toRingHom Q] {b₁ b₂ : B} (h : Commute b₁ b₂) (i j : I) :
    evalPair b₁ b₂ (Q j i) = evalPair b₂ b₁ (Q i j) := by
  rw [NilHecke.IsParameterMatrix.apply_swap (σ := (varSwap R).toRingHom) (Q := Q) i j]
  exact evalPair_varSwap_of_commute h (Q i j)

/-- Multiplicativity of `PaperLib.QuiverHecke.evalTriple b₁ b₂ b₃` when `b₁, b₂, b₃` pairwise
commute. -/
theorem evalTriple_mul_of_commute {b₁ b₂ b₃ : B} (h₁₂ : Commute b₁ b₂) (h₁₃ : Commute b₁ b₃)
    (h₂₃ : Commute b₂ b₃) (F₁ F₂ : MvPolynomial (Fin 3) R) :
    evalTriple b₁ b₂ b₃ (F₁ * F₂) = evalTriple b₁ b₂ b₃ F₁ * evalTriple b₁ b₂ b₃ F₂ := by
  induction F₁ using MvPolynomial.induction_on' with
  | monomial m₁ r₁ =>
    induction F₂ using MvPolynomial.induction_on' with
    | monomial m₂ r₂ =>
      rw [MvPolynomial.monomial_mul_monomial, evalTriple_monomial, evalTriple_monomial,
        evalTriple_monomial, mul_smul, smul_mul_assoc, mul_smul_comm]
      congr 2; simp only [Finsupp.add_apply, pow_add]
      have hcomm1 := ((h₁₂.pow_pow (m₂ 0) (m₁ 1)).mul_right (h₁₃.pow_pow (m₂ 0) (m₁ 2))).eq
      have hcomm2 := (h₂₃.pow_pow (m₂ 1) (m₁ 2)).eq
      calc b₁ ^ m₁ 0 * b₁ ^ m₂ 0 * (b₂ ^ m₁ 1 * b₂ ^ m₂ 1) * (b₃ ^ m₁ 2 * b₃ ^ m₂ 2)
        _ = b₁ ^ m₁ 0 * b₁ ^ m₂ 0 * (b₂ ^ m₁ 1 * (b₂ ^ m₂ 1 * b₃ ^ m₁ 2)) * b₃ ^ m₂ 2 := by
          simp only [mul_assoc]
        _ = b₁ ^ m₁ 0 * (b₁ ^ m₂ 0 * (b₂ ^ m₁ 1 * b₃ ^ m₁ 2)) * b₂ ^ m₂ 1 * b₃ ^ m₂ 2 := by
          rw [hcomm2]; simp only [mul_assoc]
        _ = (b₁ ^ m₁ 0 * b₂ ^ m₁ 1 * b₃ ^ m₁ 2) * (b₁ ^ m₂ 0 * b₂ ^ m₂ 1 * b₃ ^ m₂ 2) := by
          rw [hcomm1]; simp only [mul_assoc]
    | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]

/-- Compatibility of `PaperLib.QuiverHecke.evalTriple` with `PaperLib.QuiverHecke.embed01`. -/
@[simp, grind =] theorem evalTriple_embed01 (b₁ b₂ b₃ : B) (P : MvPolynomial (Fin 2) R) :
    evalTriple b₁ b₂ b₃ (embed01 R P) = evalPair b₁ b₂ P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [embed01_def, MvPolynomial.rename_monomial, evalTriple_monomial, evalPair_monomial]
    have hinj : Function.Injective (Fin.cons (0 : Fin 3) (Fin.cons 1 finZeroElim)) := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> simp at hxy ⊢
    have h2 : Finsupp.mapDomain (Fin.cons (0 : Fin 3) (Fin.cons 1 finZeroElim)) m 2 = 0 := by
      apply Finsupp.mapDomain_of_notMem_range; rintro ⟨x, hx⟩; fin_cases x <;> simp at hx
    have h0 : Finsupp.mapDomain (Fin.cons (0 : Fin 3) (Fin.cons 1 finZeroElim)) m 0 = m 0 :=
      Finsupp.mapDomain_apply_of_injective hinj m (0 : Fin 2)
    have h1 : Finsupp.mapDomain (Fin.cons (0 : Fin 3) (Fin.cons 1 finZeroElim)) m 1 = m 1 :=
      Finsupp.mapDomain_apply_of_injective hinj m (1 : Fin 2)
    rw [h0, h1, h2, pow_zero, mul_one]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- Compatibility of `evalTriple` with `embed21` when `Commute b₂ b₃`. -/
theorem evalTriple_embed21 {b₁ b₂ b₃ : B} (h₂₃ : Commute b₂ b₃) (P : MvPolynomial (Fin 2) R) :
    evalTriple b₁ b₂ b₃ (embed21 R P) = evalPair b₃ b₂ P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [embed21_def, MvPolynomial.rename_monomial, evalTriple_monomial, evalPair_monomial]
    have hinj : Function.Injective (Fin.cons (2 : Fin 3) (Fin.cons 1 finZeroElim)) := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> simp at hxy ⊢
    have h0 : Finsupp.mapDomain (Fin.cons (2 : Fin 3) (Fin.cons 1 finZeroElim)) m 0 = 0 := by
      apply Finsupp.mapDomain_of_notMem_range; rintro ⟨x, hx⟩; fin_cases x <;> simp at hx
    have h1 : Finsupp.mapDomain (Fin.cons (2 : Fin 3) (Fin.cons 1 finZeroElim)) m 1 = m 1 :=
      Finsupp.mapDomain_apply_of_injective hinj m (1 : Fin 2)
    have h2 : Finsupp.mapDomain (Fin.cons (2 : Fin 3) (Fin.cons 1 finZeroElim)) m 2 = m 0 :=
      Finsupp.mapDomain_apply_of_injective hinj m (0 : Fin 2)
    rw [h0, h1, h2, pow_zero, one_mul, (h₂₃.pow_pow _ _).eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

end EvalSemiring

section EvalCommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Over a commutative `R`-algebra `A`, `evalPair` coincides with `MvPolynomial.aeval`. -/
theorem evalPair_eq_aeval (a₁ a₂ : A) (P : MvPolynomial (Fin 2) R) :
    evalPair a₁ a₂ P = MvPolynomial.aeval (Fin.cons a₁ (Fin.cons a₂ finZeroElim)) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [evalPair_monomial, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod_pow,
      Fin.prod_univ_two]; rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq]

/-- Over a commutative `R`-algebra `A`, `evalTriple` coincides with `MvPolynomial.aeval`. -/
theorem evalTriple_eq_aeval (a₁ a₂ a₃ : A) (F : MvPolynomial (Fin 3) R) :
    evalTriple a₁ a₂ a₃ F =
      MvPolynomial.aeval (Fin.cons a₁ (Fin.cons a₂ (Fin.cons a₃ finZeroElim))) F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [evalTriple_monomial, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod_pow,
      Fin.prod_univ_three]; rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq]

end EvalCommSemiring

section EvalRingBraid

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

private lemma evalTriple_rename_swap_zero_two {b₁ b₂ b₃ : B} (h₁₂ : Commute b₁ b₂)
    (h₁₃ : Commute b₁ b₃) (h₂₃ : Commute b₂ b₃) (F : MvPolynomial (Fin 3) R) :
    evalTriple b₁ b₂ b₃ (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) F) =
      evalTriple b₃ b₂ b₁ F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m r =>
    have hren : MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) (MvPolynomial.monomial m r) =
        MvPolynomial.monomial (m.equivMapDomain (Equiv.swap 0 2)) r := by
      rw [MvPolynomial.rename_monomial]
      exact congrArg (fun d : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial d r)
        (Finsupp.ext fun x ↦ Finsupp.mapDomain_equiv_apply (f := Equiv.swap (0 : Fin 3) 2) m x)
    rw [hren, evalTriple_monomial, evalTriple_monomial]
    simp only [Finsupp.equivMapDomain_apply, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0)
        (by decide : (1 : Fin 3) ≠ 2)]
    rw [commute_triple_reverse h₁₂ h₁₃ h₂₃]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- Evaluating `klrBraidDiff P` at pairwise commuting `b₁, b₂, b₃ ∈ B` satisfies
`(b₁ - b₃) * evalTriple b₁ b₂ b₃ (klrBraidDiff P) = evalPair b₁ b₂ P - evalPair b₃ b₂ P`. -/
theorem sub_mul_evalTriple_klrBraidDiff {b₁ b₂ b₃ : B} (h₁₂ : Commute b₁ b₂)
    (h₁₃ : Commute b₁ b₃) (h₂₃ : Commute b₂ b₃) (P : MvPolynomial (Fin 2) R) :
    (b₁ - b₃) * evalTriple b₁ b₂ b₃ (klrBraidDiff P) = evalPair b₁ b₂ P - evalPair b₃ b₂ P := by
  have hmul := congrArg (evalTriple b₁ b₂ b₃) (mul_klrBraidDiff P)
  rwa [evalTriple_mul_of_commute h₁₂ h₁₃ h₂₃, map_sub, evalTriple_X_zero, evalTriple_X_two,
    map_sub, evalTriple_embed01, evalTriple_embed21 h₂₃] at hmul

/-- Outer-variable evaluation symmetry `evalTriple b₃ b₂ b₁ (klrBraidDiff P) =
evalTriple b₁ b₂ b₃ (klrBraidDiff P)` for pairwise commuting `b₁, b₂, b₃ ∈ B`. -/
theorem evalTriple_swap_outer_klrBraidDiff {b₁ b₂ b₃ : B} (h₁₂ : Commute b₁ b₂)
    (h₁₃ : Commute b₁ b₃) (h₂₃ : Commute b₂ b₃) (P : MvPolynomial (Fin 2) R) :
    evalTriple b₃ b₂ b₁ (klrBraidDiff P) = evalTriple b₁ b₂ b₃ (klrBraidDiff P) := by
  rw [← evalTriple_rename_swap_zero_two h₁₂ h₁₃ h₂₃, rename_swap_zero_two_klrBraidDiff]

end EvalRingBraid

end PaperLib.QuiverHecke
