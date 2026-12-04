module

public import PaperLib.RepresentationTheory.Character.GroupDeterminant.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Trace

/-!
# Dedekind's Group Determinant Factorization and Elementary Abelian Polynomial Evaluations

This module establishes Dedekind's factorization of the group determinant for finite commutative
groups over fields containing enough roots of unity, together with specialization to complex
characters, matrix power traces, characteristic polynomials, and multivariate polynomial projections
onto elementary abelian `p`-groups.

## Main definitions

* `PaperLib.Group.charBasis`: the `K`-basis of `MonoidAlgebra K G` indexed by `G →* Kˣ` formed from
  the character idempotents `TauCeti.charIdempotent`.
* `PaperLib.MvPolynomial.evalGroupAlgebra`, `PaperLib.MvPolynomial.elemAbelianGroupDet`: surjective
  `ℤ`-algebra projection from `MvPolynomial (Fin n) ℤ` onto
  `MonoidAlgebra ℤ (Fin n → Multiplicative (ZMod p))` and its integral group determinant.
* `PaperLib.MvPolynomial.biPolyToGroupAlgebra`, `PaperLib.MvPolynomial.biPolyGroupDet`: bivariate
  specialization for `Multiplicative (ZMod p) × Multiplicative (ZMod p)`.

## Main results

* `PaperLib.Group.linearIndependent_charIdempotent`, `PaperLib.Group.span_charIdempotent`,
  `PaperLib.Group.toMatrix_charBasis_mulLeft_apply`, and
  `PaperLib.Group.toMatrix_charBasis_mulLeft`: diagonalization of left multiplication on
  `MonoidAlgebra K G` in the character-idempotent basis.
* `PaperLib.Group.algebraMap_groupDet_eq_prod_hom`: Dedekind's determinant factorization over any
  field `K` with enough roots of unity in which `Nat.card G` is a unit.
* `PaperLib.Group.groupDet_eq_prod_complex`, `PaperLib.Group.intCast_groupDet_eq_prod_complex`,
  `PaperLib.Group.intCast_trace_groupMatrix_pow_eq_sum_complex`, and
  `PaperLib.Group.charpoly_neg_groupMatrix_map_complex`: complex specializations of the determinant,
  power traces, and characteristic polynomial of `-groupMatrix a`.
* `PaperLib.MvPolynomial.evalGroupAlgebra_surjective`,
  `PaperLib.MvPolynomial.intGroupDetImage_fin_elemAbelian_eq_range`,
  `PaperLib.MvPolynomial.intCast_elemAbelianGroupDet_eq_prod_of_isPrimitiveRoot`, and
  `PaperLib.MvPolynomial.intCast_elemAbelianGroupDet_eq_prod_complex`: root-of-unity product
  formulas for elementary abelian `p`-groups.
* `PaperLib.MvPolynomial.biPolyToGroupAlgebra_surjective`,
  `PaperLib.MvPolynomial.biPolyGroupDet_eq_elemAbelianGroupDet`,
  `PaperLib.MvPolynomial.intGroupDetImage_prod_zmod_eq_range`,
  `PaperLib.MvPolynomial.intCast_biPolyGroupDet_eq_prod_of_isPrimitiveRoot`, and
  `PaperLib.MvPolynomial.intCast_biPolyGroupDet_eq_prod_complex`: bivariate specializations.

## References

* K. W. Johnson, *Group Matrices, Group Determinants and Representation Theory*, Springer, 2019,
  DOI: `10.1007/978-3-030-28300-1`.
* K. Conrad, *The origin of representation theory*, Enseign. Math. (2) **44** (1998), 361–392,
  DOI: `10.5169/seals-63909`.
-/

public section

namespace PaperLib.Group

section CharBasis

variable {G K : Type*} [CommGroup G] [Fintype G] [Field K]

private theorem charIdempotent_ne_zero (hG : IsUnit (Nat.card G : K)) (χ : G →* Kˣ) :
    (TauCeti.charIdempotent χ : MonoidAlgebra K G) ≠ 0 := by
  intro h0
  have hcoeff : (TauCeti.charIdempotent χ : MonoidAlgebra K G).coeff 1 = 0 := by
    rw [h0]
    rfl
  rw [TauCeti.coeff_charIdempotent, map_one, inv_one, Units.val_one, mul_one] at hcoeff
  have hmul := congrArg (· * (Nat.card G : K)) hcoeff
  rw [Ring.inverse_mul_cancel _ hG, zero_mul] at hmul
  exact one_ne_zero hmul

/-- The character idempotents `TauCeti.charIdempotent` of a finite commutative group `G` over a
field `K` in which `Nat.card G` is a unit are linearly independent over `K`. -/
theorem linearIndependent_charIdempotent (hG : IsUnit (Nat.card G : K)) :
    LinearIndependent K (TauCeti.charIdempotent : (G →* Kˣ) → MonoidAlgebra K G) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc ψ
  have hmul := congrArg (TauCeti.charIdempotent ψ * ·) hc
  rw [Finset.mul_sum, mul_zero] at hmul
  have hterm :
      ∑ χ : G →* Kˣ, TauCeti.charIdempotent ψ * (c χ • TauCeti.charIdempotent χ) =
        c ψ • TauCeti.charIdempotent ψ := by
    rw [Finset.sum_eq_single ψ]
    · rw [mul_smul_comm, (TauCeti.isIdempotentElem_charIdempotent ψ).eq]
    · intro χ _ hne
      rw [mul_smul_comm, TauCeti.charIdempotent_mul_charIdempotent_of_ne hne.symm, smul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ ψ) hmem
  have hzero : c ψ • (TauCeti.charIdempotent ψ : MonoidAlgebra K G) = 0 := by
    rw [← hterm]
    exact hmul
  exact (smul_eq_zero.mp hzero).resolve_right (charIdempotent_ne_zero hG ψ)

private theorem monoidAlgebra_eq_sum_single (x : MonoidAlgebra K G) :
    x = ∑ g : G, x.coeff g • MonoidAlgebra.single g (1 : K) := by
  classical
  ext h
  simp [MonoidAlgebra.coeff_sum]

private theorem mul_charIdempotent_eq (x : MonoidAlgebra K G) (χ : G →* Kˣ) :
    x * TauCeti.charIdempotent χ =
      (∑ g : G, x.coeff g * (χ g : K)) • TauCeti.charIdempotent χ := by
  calc
    x * TauCeti.charIdempotent χ
      = (∑ g : G, x.coeff g • MonoidAlgebra.single g (1 : K)) * TauCeti.charIdempotent χ := by
          rw [← monoidAlgebra_eq_sum_single x]
    _ = ∑ g : G, x.coeff g • (MonoidAlgebra.single g (1 : K) * TauCeti.charIdempotent χ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ ↦ smul_mul_assoc _ _ _
    _ = ∑ g : G, x.coeff g • ((χ g : K) • TauCeti.charIdempotent χ) := by
          simp_rw [TauCeti.single_mul_charIdempotent]
    _ = (∑ g : G, x.coeff g * (χ g : K)) • TauCeti.charIdempotent χ := by
          simp_rw [smul_smul, ← Finset.sum_smul]

variable [HasEnoughRootsOfUnity K (Monoid.exponent G)]

private theorem eq_sum_charIdempotent (hG : IsUnit (Nat.card G : K)) (x : MonoidAlgebra K G) :
    x = ∑ χ : G →* Kˣ, (∑ g : G, x.coeff g * (χ g : K)) • TauCeti.charIdempotent χ := by
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * ∑ χ : G →* Kˣ, TauCeti.charIdempotent χ := by rw [TauCeti.sum_charIdempotent hG]
    _ = ∑ χ : G →* Kˣ, x * TauCeti.charIdempotent χ := Finset.mul_sum _ _ _
    _ = ∑ χ : G →* Kˣ, (∑ g : G, x.coeff g * (χ g : K)) • TauCeti.charIdempotent χ :=
          Finset.sum_congr rfl fun χ _ ↦ mul_charIdempotent_eq x χ

/-- The character idempotents `TauCeti.charIdempotent` span `MonoidAlgebra K G` over `K` when `K`
has enough roots of unity and `Nat.card G` is a unit in `K`. -/
theorem span_charIdempotent (hG : IsUnit (Nat.card G : K)) :
    Submodule.span K (Set.range (TauCeti.charIdempotent : (G →* Kˣ) → MonoidAlgebra K G)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rw [eq_sum_charIdempotent hG x]
  exact Submodule.sum_mem _ fun χ _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self χ))

/-- The character-idempotent `K`-basis of `MonoidAlgebra K G` for a finite commutative group `G`
over a field `K` with enough roots of unity in which `Nat.card G` is a unit. -/
noncomputable def charBasis (hG : IsUnit (Nat.card G : K)) :
    Module.Basis (G →* Kˣ) K (MonoidAlgebra K G) :=
  Module.Basis.mk (linearIndependent_charIdempotent hG) (span_charIdempotent hG).ge

/-- Evaluating `PaperLib.Group.charBasis` at a character `χ` yields `TauCeti.charIdempotent χ`. -/
@[simp]
theorem charBasis_apply (hG : IsUnit (Nat.card G : K)) (χ : G →* Kˣ) :
    charBasis hG χ = TauCeti.charIdempotent χ := by
  exact Module.Basis.mk_apply _ _ χ

/-- The coordinate of `x : MonoidAlgebra K G` along `Group.charBasis hG χ` is the character sum
`∑ g : G, x.coeff g * (χ g : K)`. -/
theorem charBasis_repr_apply (hG : IsUnit (Nat.card G : K))
    (x : MonoidAlgebra K G) (χ : G →* Kˣ) :
    (charBasis hG).repr x χ = ∑ g : G, x.coeff g * (χ g : K) := by
  classical
  have hx : x = ∑ ψ : G →* Kˣ, (∑ g : G, x.coeff g * (ψ g : K)) • charBasis hG ψ := by
    simpa only [charBasis_apply] using eq_sum_charIdempotent hG x
  conv_lhs => rw [hx]
  simp [-charBasis_apply, Finsupp.single_apply]

/-- Left multiplication by `x : MonoidAlgebra K G` scales each character basis vector
`Group.charBasis hG χ` by the Fourier coefficient `∑ g : G, x.coeff g * (χ g : K)`. -/
theorem toMatrix_charBasis_mulLeft_apply (hG : IsUnit (Nat.card G : K))
    (x : MonoidAlgebra K G) (χ : G →* Kˣ) :
    LinearMap.mulLeft K x (charBasis hG χ) =
      (∑ g : G, x.coeff g * (χ g : K)) • charBasis hG χ := by
  rw [LinearMap.mulLeft_apply, charBasis_apply, mul_charIdempotent_eq]

/-- With respect to `Group.charBasis`, the matrix of left multiplication by
`x : MonoidAlgebra K G` is diagonal with entries `∑ g : G, x.coeff g * (χ g : K)`. -/
theorem toMatrix_charBasis_mulLeft [DecidableEq (G →* Kˣ)] (hG : IsUnit (Nat.card G : K))
    (x : MonoidAlgebra K G) :
    LinearMap.toMatrix (charBasis hG) (charBasis hG) (LinearMap.mulLeft K x) =
      Matrix.diagonal fun χ ↦ ∑ g : G, x.coeff g * (χ g : K) := by
  ext ψ χ
  rw [LinearMap.toMatrix_apply, toMatrix_charBasis_mulLeft_apply, map_smul,
    Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
    Matrix.diagonal_apply]
  by_cases h : ψ = χ
  · subst h
    simp
  · simp [h, Ne.symm h]

end CharBasis

section DedekindFactorization

private theorem hasEnoughRootsOfUnity_complex (G : Type*) [Group G] [Finite G] :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
  HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity (Monoid.exponent G)).ge

private theorem isUnit_natCard_complex (G : Type*) [Group G] [Finite G] :
    IsUnit (Nat.card G : ℂ) :=
  (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit

/-- **Dedekind's factorization** over a field `K` with enough roots of unity in which
`Nat.card G` is a unit: for any finite commutative group `G` and `a : G → R`, the image of
`Group.groupDet a` in `K` factors as the product of the character linear forms over `G →* Kˣ`. -/
theorem algebraMap_groupDet_eq_prod_hom {G R K : Type*} [CommGroup G] [Fintype G]
    [CommRing R] [Field K] [Algebra R K] [HasEnoughRootsOfUnity K (Monoid.exponent G)]
    (hG : IsUnit (Nat.card G : K)) (a : G → R) :
    algebraMap R K (groupDet a) =
      ∏ χ : G →* Kˣ, ∑ g : G, algebraMap R K (a g) * (χ g : K) := by
  classical
  let x : MonoidAlgebra K G :=
    MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g ↦ algebraMap R K (a g))
  have hx : ∀ g : G, x.coeff g = algebraMap R K (a g) := fun _ ↦ rfl
  rw [← groupDet_map (algebraMap R K) a]
  change groupDet (fun g ↦ x.coeff g) = _
  rw [groupDet_eq_det_mulLeft, ← LinearMap.det_toMatrix (charBasis hG),
    toMatrix_charBasis_mulLeft hG x, Matrix.det_diagonal]
  simp only [hx]

/-- **Dedekind's factorization over `ℂ`** for complex-valued functions on a finite commutative
group `G`. -/
theorem groupDet_eq_prod_complex {G : Type*} [CommGroup G] [Fintype G] (a : G → ℂ) :
    groupDet a = ∏ χ : G →* ℂˣ, ∑ g : G, a g * (χ g : ℂ) := by
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := hasEnoughRootsOfUnity_complex G
  simpa using algebraMap_groupDet_eq_prod_hom (R := ℂ) (K := ℂ) (isUnit_natCard_complex G) a

/-- **Dedekind's factorization over `ℂ`** for integer-valued functions on a finite commutative
group `G`. -/
theorem intCast_groupDet_eq_prod_complex {G : Type*} [CommGroup G] [Fintype G] (a : G → ℤ) :
    ((groupDet a : ℤ) : ℂ) = ∏ χ : G →* ℂˣ, ∑ g : G, (a g : ℂ) * (χ g : ℂ) := by
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := hasEnoughRootsOfUnity_complex G
  simpa using algebraMap_groupDet_eq_prod_hom (R := ℤ) (K := ℂ) (isUnit_natCard_complex G) a

/-- Over `ℂ`, the trace of the `r`-th power of the group matrix `Group.groupMatrix a` equals the
sum of the `r`-th powers of the character linear forms `∑ g : G, (a g : ℂ) * (χ g : ℂ)`. -/
theorem intCast_trace_groupMatrix_pow_eq_sum_complex {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (a : G → ℤ) (r : ℕ) :
    (((groupMatrix a ^ r).trace : ℤ) : ℂ) =
      ∑ χ : G →* ℂˣ, (∑ g : G, (a g : ℂ) * (χ g : ℂ)) ^ r := by
  classical
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := hasEnoughRootsOfUnity_complex G
  have hG : IsUnit (Nat.card G : ℂ) := isUnit_natCard_complex G
  let x : MonoidAlgebra ℂ G :=
    MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g ↦ (a g : ℂ))
  have hx : ∀ g : G, x.coeff g = (a g : ℂ) := fun _ ↦ rfl
  have hmat : (groupMatrix a).map (Int.castRingHom ℂ) =
      LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
        (LinearMap.mulLeft ℂ x) := by
    rw [groupMatrix_map]
    exact (groupMatrix_toMatrix_mulLeft x).symm
  calc
    (((groupMatrix a ^ r).trace : ℤ) : ℂ)
      = ((groupMatrix a ^ r).map (Int.castRingHom ℂ)).trace :=
          AddMonoidHom.map_trace (Int.castRingHom ℂ) (groupMatrix a ^ r)
    _ = (((groupMatrix a).map (Int.castRingHom ℂ)) ^ r).trace := by
          rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
    _ = ((LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
          (LinearMap.mulLeft ℂ x)) ^ r).trace := by
          rw [hmat]
    _ = (LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
          (LinearMap.mulLeft ℂ x ^ r)).trace := by
          rw [LinearMap.toMatrix_pow]
    _ = LinearMap.trace ℂ (MonoidAlgebra ℂ G) (LinearMap.mulLeft ℂ x ^ r) :=
          (LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ) _).symm
    _ = (LinearMap.toMatrix (charBasis hG) (charBasis hG) (LinearMap.mulLeft ℂ x ^ r)).trace :=
          LinearMap.trace_eq_matrix_trace ℂ (charBasis hG) _
    _ = ((LinearMap.toMatrix (charBasis hG) (charBasis hG) (LinearMap.mulLeft ℂ x)) ^ r).trace := by
          rw [← LinearMap.toMatrix_pow]
    _ = ((Matrix.diagonal fun χ : G →* ℂˣ ↦ ∑ g : G, (a g : ℂ) * (χ g : ℂ)) ^ r).trace := by
          rw [toMatrix_charBasis_mulLeft hG x]
          simp only [hx]
    _ = ∑ χ : G →* ℂˣ, (∑ g : G, (a g : ℂ) * (χ g : ℂ)) ^ r := by
          rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
          rfl

/-- Over `ℂ`, the characteristic polynomial of `-Group.groupMatrix a` splits completely into the
linear factors `X + C (∑ g : G, (a g : ℂ) * (χ g : ℂ))`. -/
theorem charpoly_neg_groupMatrix_map_complex {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (a : G → ℤ) :
    (-groupMatrix a).charpoly.map (Int.castRingHom ℂ) =
      ∏ χ : G →* ℂˣ, (Polynomial.X + Polynomial.C (∑ g : G, (a g : ℂ) * (χ g : ℂ))) := by
  classical
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := hasEnoughRootsOfUnity_complex G
  have hG : IsUnit (Nat.card G : ℂ) := isUnit_natCard_complex G
  have : Module.Free ℂ (MonoidAlgebra ℂ G) := .of_basis (MonoidAlgebra.basis G ℂ)
  have : Module.Finite ℂ (MonoidAlgebra ℂ G) := .of_basis (MonoidAlgebra.basis G ℂ)
  let x : MonoidAlgebra ℂ G :=
    MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g ↦ (a g : ℂ))
  have hneg : (-groupMatrix a).map (Int.castRingHom ℂ) =
      LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
        (LinearMap.mulLeft ℂ (-x)) := by
    have hmul_neg : LinearMap.mulLeft ℂ (-x) = -LinearMap.mulLeft ℂ x := by
      ext y
      simp
    rw [Matrix.map_neg _ (map_neg (Int.castRingHom ℂ)), hmul_neg, map_neg, groupMatrix_map]
    exact congrArg Neg.neg (groupMatrix_toMatrix_mulLeft x).symm
  calc
    (-groupMatrix a).charpoly.map (Int.castRingHom ℂ)
      = ((-groupMatrix a).map (Int.castRingHom ℂ)).charpoly :=
          (Matrix.charpoly_map (-groupMatrix a) (Int.castRingHom ℂ)).symm
    _ = (LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
          (LinearMap.mulLeft ℂ (-x))).charpoly := by
          rw [hneg]
    _ = (LinearMap.mulLeft ℂ (-x)).charpoly :=
          LinearMap.charpoly_toMatrix _ (MonoidAlgebra.basis G ℂ)
    _ = (LinearMap.toMatrix (charBasis hG) (charBasis hG) (LinearMap.mulLeft ℂ (-x))).charpoly :=
          (LinearMap.charpoly_toMatrix _ (charBasis hG)).symm
    _ = (Matrix.diagonal fun χ : G →* ℂˣ ↦ ∑ g : G, (-x).coeff g * (χ g : ℂ)).charpoly := by
          rw [toMatrix_charBasis_mulLeft hG (-x)]
    _ = ∏ χ : G →* ℂˣ, (Polynomial.X - Polynomial.C (∑ g : G, (-x).coeff g * (χ g : ℂ))) :=
          Matrix.charpoly_diagonal _
    _ = ∏ χ : G →* ℂˣ, (Polynomial.X + Polynomial.C (∑ g : G, (a g : ℂ) * (χ g : ℂ))) := by
          refine Finset.prod_congr rfl fun χ _ ↦ ?_
          have hxneg : ∑ g : G, (-x).coeff g * (χ g : ℂ) = -∑ g : G, (a g : ℂ) * (χ g : ℂ) := by
            simp only [MonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_mul,
              Finset.sum_neg_distrib]
            rfl
          rw [hxneg, map_neg, sub_neg_eq_add]

end DedekindFactorization

end PaperLib.Group

namespace PaperLib.MvPolynomial

section ElemAbelian

/-- The canonical `ℤ`-algebra homomorphism from `MvPolynomial (Fin n) ℤ` onto the integral group
algebra `MonoidAlgebra ℤ (Fin n → Multiplicative (ZMod p))`, sending `X i` to the `i`-th
coordinate generator `MonoidAlgebra.single (Pi.mulSingle i (.ofAdd 1)) 1`. -/
noncomputable def evalGroupAlgebra (n p : ℕ) :
    MvPolynomial (Fin n) ℤ →ₐ[ℤ] MonoidAlgebra ℤ (Fin n → Multiplicative (ZMod p)) :=
  MvPolynomial.aeval fun i ↦ MonoidAlgebra.single (Pi.mulSingle i (.ofAdd 1)) 1

/-- Definitional expansion of `PaperLib.MvPolynomial.evalGroupAlgebra`. -/
theorem evalGroupAlgebra_def (n p : ℕ) :
    evalGroupAlgebra n p =
      MvPolynomial.aeval fun i ↦ MonoidAlgebra.single (Pi.mulSingle i (.ofAdd 1)) 1 := by
  rfl

/-- Evaluation of `PaperLib.MvPolynomial.evalGroupAlgebra` on the variable `X i`. -/
@[simp]
theorem evalGroupAlgebra_X (n p : ℕ) (i : Fin n) :
    evalGroupAlgebra n p (MvPolynomial.X i) =
      MonoidAlgebra.single (Pi.mulSingle i (.ofAdd 1)) 1 := by
  exact MvPolynomial.aeval_X _ i

private theorem mulSingle_ofAdd_one_pow (n p : ℕ) [NeZero p]
    (g : Fin n → Multiplicative (ZMod p)) (i : Fin n) :
    Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p)) i (.ofAdd 1) ^ (g i).toAdd.val =
      Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p)) i (g i) := by
  have h1 : (Multiplicative.ofAdd (1 : ZMod p)) ^ (g i).toAdd.val = g i := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  rw [← Pi.mulSingle_pow, h1]

/-- `PaperLib.MvPolynomial.evalGroupAlgebra` is surjective onto the integral group algebra
`MonoidAlgebra ℤ (Fin n → Multiplicative (ZMod p))`. -/
theorem evalGroupAlgebra_surjective (n p : ℕ) [NeZero p] :
    Function.Surjective (evalGroupAlgebra n p) := by
  intro x
  have hsingle (g : Fin n → Multiplicative (ZMod p)) :
      ∃ F : MvPolynomial (Fin n) ℤ, evalGroupAlgebra n p F = MonoidAlgebra.single g 1 := by
    refine ⟨∏ i : Fin n, MvPolynomial.X i ^ (g i).toAdd.val, ?_⟩
    rw [map_prod]
    have hprod :
        ∏ i : Fin n, evalGroupAlgebra n p (MvPolynomial.X i ^ (g i).toAdd.val) =
          ∏ i : Fin n, MonoidAlgebra.single
            (Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p)) i (g i)) (1 : ℤ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, evalGroupAlgebra_X, MonoidAlgebra.single_pow, one_pow,
        mulSingle_ofAdd_one_pow]
    rw [hprod]
    have hsing :
        ∏ i : Fin n, MonoidAlgebra.single
            (Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p)) i (g i)) (1 : ℤ) =
          MonoidAlgebra.single
            (∏ i : Fin n, Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p)) i (g i)) (1 : ℤ) := by
      simp
    rw [hsing, Finset.univ_prod_mulSingle]
  choose F hF using hsingle
  refine ⟨∑ g : Fin n → Multiplicative (ZMod p), MvPolynomial.C (x.coeff g) * F g, ?_⟩
  rw [map_sum]
  have hsum :
      ∑ g : Fin n → Multiplicative (ZMod p),
          evalGroupAlgebra n p (MvPolynomial.C (x.coeff g) * F g) =
        ∑ g : Fin n → Multiplicative (ZMod p), x.coeff g • MonoidAlgebra.single g (1 : ℤ) := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hF g,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hsum]
  ext h
  simp [MonoidAlgebra.coeff_sum]

/-- The integral group determinant of the image of `F : MvPolynomial (Fin n) ℤ` under
`PaperLib.MvPolynomial.evalGroupAlgebra n p`. -/
noncomputable def elemAbelianGroupDet (n p : ℕ) [NeZero p] (F : MvPolynomial (Fin n) ℤ) : ℤ :=
  PaperLib.MonoidAlgebra.groupDet (evalGroupAlgebra n p F)

/-- Definitional expansion of `PaperLib.MvPolynomial.elemAbelianGroupDet`. -/
theorem elemAbelianGroupDet_def (n p : ℕ) [NeZero p] (F : MvPolynomial (Fin n) ℤ) :
    elemAbelianGroupDet n p F = PaperLib.MonoidAlgebra.groupDet (evalGroupAlgebra n p F) := by
  rfl

/-- `PaperLib.MvPolynomial.elemAbelianGroupDet` sends `1` to `1`. -/
@[simp]
theorem elemAbelianGroupDet_one (n p : ℕ) [NeZero p] :
    elemAbelianGroupDet n p 1 = 1 := by
  rw [elemAbelianGroupDet_def, map_one, PaperLib.MonoidAlgebra.groupDet_one]

/-- `PaperLib.MvPolynomial.elemAbelianGroupDet` is multiplicative. -/
@[simp]
theorem elemAbelianGroupDet_mul (n p : ℕ) [NeZero p] (F₁ F₂ : MvPolynomial (Fin n) ℤ) :
    elemAbelianGroupDet n p (F₁ * F₂) =
      elemAbelianGroupDet n p F₁ * elemAbelianGroupDet n p F₂ := by
  rw [elemAbelianGroupDet_def, map_mul, PaperLib.MonoidAlgebra.groupDet_mul,
    elemAbelianGroupDet_def, elemAbelianGroupDet_def]

/-- `PaperLib.MvPolynomial.elemAbelianGroupDet` preserves natural-number powers. -/
@[simp]
theorem elemAbelianGroupDet_pow (n p : ℕ) [NeZero p] (F : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    elemAbelianGroupDet n p (F ^ k) = elemAbelianGroupDet n p F ^ k := by
  rw [elemAbelianGroupDet_def, map_pow, PaperLib.MonoidAlgebra.groupDet_pow,
    elemAbelianGroupDet_def]

/-- For odd `p`, negating `F` negates `PaperLib.MvPolynomial.elemAbelianGroupDet n p F`. -/
theorem elemAbelianGroupDet_neg {n p : ℕ} [NeZero p] (hp : Odd p)
    (F : MvPolynomial (Fin n) ℤ) :
    elemAbelianGroupDet n p (-F) = -elemAbelianGroupDet n p F := by
  rw [elemAbelianGroupDet_def, map_neg, PaperLib.MonoidAlgebra.groupDet_neg,
    elemAbelianGroupDet_def]
  have hcard : Odd (Fintype.card (Fin n → Multiplicative (ZMod p))) := by
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_multiplicative, ZMod.card] using
      hp.pow
  rw [hcard.neg_one_pow, neg_one_mul]

/-- The integral group determinant image of `Fin n → Multiplicative (ZMod p)` equals the range of
`PaperLib.MvPolynomial.elemAbelianGroupDet n p`. -/
theorem intGroupDetImage_fin_elemAbelian_eq_range (n p : ℕ) [NeZero p] :
    PaperLib.Group.intGroupDetImage (Fin n → Multiplicative (ZMod p)) =
      Set.range (elemAbelianGroupDet n p) := by
  ext d
  rw [PaperLib.Group.mem_intGroupDetImage_iff_monoidAlgebra, Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨F, rfl⟩ := evalGroupAlgebra_surjective n p x
    exact ⟨F, rfl⟩
  · rintro ⟨F, rfl⟩
    exact ⟨evalGroupAlgebra n p F, rfl⟩

private lemma modEq_mul_val_one (p k : ℕ) :
    k * (1 : ZMod p).val ≡ k [MOD p] := by
  have h1 : (1 : ZMod p).val = 1 % p := by
    simpa using ZMod.val_natCast p 1
  rw [h1]
  simpa [mul_one] using (Nat.mod_modEq 1 p).mul_left k

private lemma exists_pow_eq_char_mulSingle {n p : ℕ} [NeZero p] {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (χ : (Fin n → Multiplicative (ZMod p)) →* Kˣ) (i : Fin n) :
    ∃ k < p,
      ζ ^ k = (χ (Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p)) i (.ofAdd 1)) : K) := by
  have hsing : (Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p)) i (.ofAdd 1)) ^ p = 1 := by
    ext j
    by_cases hij : j = i
    · subst hij
      simp [← ofAdd_nsmul]
    · simp [hij]
  have hpow :
      ((χ (Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p)) i (.ofAdd 1)) : Kˣ) : K) ^ p =
        1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hsing, map_one, Units.val_one]
  exact hζ.eq_pow_of_pow_eq_one hpow

private lemma prod_unit_pow_mulSingle (n p : ℕ) [NeZero p] {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (v : Fin n → Fin p) (i : Fin n) :
    ((∏ j : Fin n, (hζ.isUnit (NeZero.ne p)).unit ^
        ((v j : ℕ) * (Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p))
          i (.ofAdd 1) j).toAdd.val) : Kˣ) : K) =
      ζ ^ (v i : ℕ) := by
  let u : Kˣ := (hζ.isUnit (NeZero.ne p)).unit
  have hu : (u : K) = ζ := IsUnit.unit_spec _
  have hu_pow : u ^ p = 1 := Units.ext (by simpa [hu] using hζ.pow_eq_one)
  have hsingle :
      (∏ j : Fin n, u ^ ((v j : ℕ) * (Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p))
          i (.ofAdd 1) j).toAdd.val)) =
        u ^ ((v i : ℕ) * (1 : ZMod p).val) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.mulSingle_eq_of_ne hji]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hsingle, pow_eq_pow_of_modEq (modEq_mul_val_one p (v i : ℕ)) hu_pow,
    Units.val_pow_eq_pow_val, hu]

private noncomputable def elemAbelianCharToFun (n p : ℕ) [NeZero p] {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (v : Fin n → Fin p) :
    (Fin n → Multiplicative (ZMod p)) →* Kˣ :=
  let u : Kˣ := (hζ.isUnit (NeZero.ne p)).unit
  have hu_pow : u ^ p = 1 := Units.ext (by simpa [u] using hζ.pow_eq_one)
  { toFun := fun g ↦ ∏ i : Fin n, u ^ ((v i : ℕ) * (g i).toAdd.val)
    map_one' := by simp
    map_mul' := fun g₁ g₂ ↦ by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hmod :
          (v i : ℕ) * ((g₁ i).toAdd + (g₂ i).toAdd).val ≡
            (v i : ℕ) * ((g₁ i).toAdd.val + (g₂ i).toAdd.val) [MOD p] := by
        rw [ZMod.val_add]
        exact (Nat.mod_modEq _ p).mul_left (v i : ℕ)
      rw [Pi.mul_apply, toAdd_mul, pow_eq_pow_of_modEq hmod hu_pow, mul_add, pow_add] }

private noncomputable def elemAbelianCharEquiv (n p : ℕ) [NeZero p] {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (Fin n → Fin p) ≃ ((Fin n → Multiplicative (ZMod p)) →* Kˣ) where
  toFun := elemAbelianCharToFun n p hζ
  invFun χ i :=
    ⟨(exists_pow_eq_char_mulSingle hζ χ i).choose,
      (exists_pow_eq_char_mulSingle hζ χ i).choose_spec.1⟩
  left_inv v := by
    ext i
    have hpow_eq :
        ζ ^ (exists_pow_eq_char_mulSingle hζ (elemAbelianCharToFun n p hζ v) i).choose =
          ζ ^ (v i : ℕ) :=
      (exists_pow_eq_char_mulSingle hζ (elemAbelianCharToFun n p hζ v) i).choose_spec.2.trans
        (prod_unit_pow_mulSingle n p hζ v i)
    exact hζ.pow_inj
      (exists_pow_eq_char_mulSingle hζ (elemAbelianCharToFun n p hζ v) i).choose_spec.1
      (v i).isLt hpow_eq
  right_inv χ := by
    refine MonoidHom.ext fun g ↦ ?_
    let u : Kˣ := (hζ.isUnit (NeZero.ne p)).unit
    have hu : (u : K) = ζ := IsUnit.unit_spec _
    have hcoord (i : Fin n) :
        u ^ (exists_pow_eq_char_mulSingle hζ χ i).choose =
          χ (Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p)) i (.ofAdd 1)) := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hu]
      exact (exists_pow_eq_char_mulSingle hζ χ i).choose_spec.2
    have hg :
        g = ∏ i : Fin n, Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p)) i (.ofAdd 1) ^
          (g i).toAdd.val := by
      calc
        g = ∏ i : Fin n, Pi.mulSingle i (g i) := (Finset.univ_prod_mulSingle g).symm
        _ = ∏ i : Fin n,
              Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p)) i (.ofAdd 1) ^ (g i).toAdd.val :=
              Finset.prod_congr rfl fun i _ ↦ (mulSingle_ofAdd_one_pow n p g i).symm
    conv_rhs => rw [hg]
    rw [map_prod]
    change (∏ i : Fin n, u ^ ((exists_pow_eq_char_mulSingle hζ χ i).choose * (g i).toAdd.val)) = _
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, pow_mul, hcoord i]

private theorem elemAbelianCharEquiv_eval {n p : ℕ} [NeZero p] {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (v : Fin n → Fin p) (i : Fin n) :
    ((elemAbelianCharEquiv n p hζ v
      (Pi.mulSingle (M := fun _ ↦ Multiplicative (ZMod p)) i (.ofAdd 1)) : Kˣ) : K) =
      ζ ^ (v i : ℕ) :=
  prod_unit_pow_mulSingle n p hζ v i

/-- Evaluation of `MvPolynomial.elemAbelianGroupDet n p F` in a characteristic-zero field `K`
containing a primitive `p`-th root of unity `ζ` as a product over all `n`-tuples in `Fin p`. -/
theorem intCast_elemAbelianGroupDet_eq_prod_of_isPrimitiveRoot {n p : ℕ} [NeZero p]
    {K : Type*} [Field K] [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (F : MvPolynomial (Fin n) ℤ) :
    ((elemAbelianGroupDet n p F : ℤ) : K) =
      ∏ v : Fin n → Fin p, MvPolynomial.aeval (fun i ↦ ζ ^ (v i : ℕ)) F := by
  let G := Fin n → Multiplicative (ZMod p)
  have hexp_dvd : Monoid.exponent G ∣ p := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ ?_
    ext i
    rw [Pi.pow_apply, Pi.one_apply, ← ofAdd_toAdd (g i), ← ofAdd_nsmul,
      nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  have hroots_p : HasEnoughRootsOfUnity K p := ⟨⟨ζ, hζ⟩, rootsOfUnity.isCyclic K p⟩
  have hroots_exp : HasEnoughRootsOfUnity K (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd K hexp_dvd
  have hG : IsUnit (Nat.card G : K) := Ne.isUnit (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hdet := PaperLib.Group.algebraMap_groupDet_eq_prod_hom (R := ℤ) (K := K) hG
    (fun g ↦ (evalGroupAlgebra n p F).coeff g)
  rw [← PaperLib.MonoidAlgebra.groupDet_def] at hdet
  have hcast :
      algebraMap ℤ K (elemAbelianGroupDet n p F) = ((elemAbelianGroupDet n p F : ℤ) : K) :=
    rfl
  rw [← hcast, elemAbelianGroupDet_def, hdet]
  have hinner (χ : G →* Kˣ) :
      ∑ g : G, algebraMap ℤ K ((evalGroupAlgebra n p F).coeff g) * (χ g : K) =
        MvPolynomial.aeval (fun i ↦ (χ (Pi.mulSingle i (.ofAdd 1)) : K)) F := by
    let φ : MonoidAlgebra ℤ G →ₐ[ℤ] K := MonoidAlgebra.lift ℤ K G ((Units.coeHom K).comp χ)
    have hφ_sum (x : MonoidAlgebra ℤ G) :
        φ x = ∑ g : G, algebraMap ℤ K (x.coeff g) * (χ g : K) := by
      rw [MonoidAlgebra.lift_apply']
      exact Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
    rw [← hφ_sum (evalGroupAlgebra n p F)]
    change (φ.comp (evalGroupAlgebra n p)) F = _
    rw [evalGroupAlgebra_def, MvPolynomial.comp_aeval]
    refine congrArg (fun f ↦ MvPolynomial.aeval f F) (funext fun i ↦ ?_)
    simp [φ]
  simp_rw [hinner]
  refine (Fintype.prod_equiv (elemAbelianCharEquiv n p hζ) _ _ fun v ↦ ?_).symm
  refine congrArg (fun f ↦ MvPolynomial.aeval f F) (funext fun i ↦ ?_)
  exact (elemAbelianCharEquiv_eval hζ v i).symm

/-- Complex specialization of
`PaperLib.MvPolynomial.intCast_elemAbelianGroupDet_eq_prod_of_isPrimitiveRoot` at
`ζ = Complex.exp (2 * Real.pi * Complex.I / p)`. -/
theorem intCast_elemAbelianGroupDet_eq_prod_complex {n p : ℕ} [NeZero p]
    (F : MvPolynomial (Fin n) ℤ) :
    ((elemAbelianGroupDet n p F : ℤ) : ℂ) =
      ∏ v : Fin n → Fin p,
        MvPolynomial.aeval (fun i ↦ Complex.exp (2 * Real.pi * Complex.I / p) ^ (v i : ℕ)) F :=
  intCast_elemAbelianGroupDet_eq_prod_of_isPrimitiveRoot
    (Complex.isPrimitiveRoot_exp p (NeZero.ne p)) F

end ElemAbelian

section BiPoly

/-- The canonical `ℤ`-algebra homomorphism from `MvPolynomial (Fin 2) ℤ` onto the integral group
algebra `MonoidAlgebra ℤ (Multiplicative (ZMod p) × Multiplicative (ZMod p))`, sending `X 0` to
`MonoidAlgebra.single (.ofAdd 1, 1) 1` and `X 1` to `MonoidAlgebra.single (1, .ofAdd 1) 1`. -/
noncomputable def biPolyToGroupAlgebra (p : ℕ) :
    MvPolynomial (Fin 2) ℤ →ₐ[ℤ]
      MonoidAlgebra ℤ (Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
  MvPolynomial.aeval
    ![MonoidAlgebra.single (.ofAdd 1, 1) 1, MonoidAlgebra.single (1, .ofAdd 1) 1]

/-- Definitional expansion of `PaperLib.MvPolynomial.biPolyToGroupAlgebra`. -/
theorem biPolyToGroupAlgebra_def (p : ℕ) :
    biPolyToGroupAlgebra p =
      MvPolynomial.aeval
        ![MonoidAlgebra.single (.ofAdd 1, 1) 1, MonoidAlgebra.single (1, .ofAdd 1) 1] := by
  rfl

/-- Evaluation of `PaperLib.MvPolynomial.biPolyToGroupAlgebra` on `X 0`. -/
@[simp]
theorem biPolyToGroupAlgebra_X_zero (p : ℕ) :
    biPolyToGroupAlgebra p (MvPolynomial.X 0) = MonoidAlgebra.single (.ofAdd 1, 1) 1 := by
  rw [biPolyToGroupAlgebra_def, MvPolynomial.aeval_X]
  rfl

/-- Evaluation of `PaperLib.MvPolynomial.biPolyToGroupAlgebra` on `X 1`. -/
@[simp]
theorem biPolyToGroupAlgebra_X_one (p : ℕ) :
    biPolyToGroupAlgebra p (MvPolynomial.X 1) = MonoidAlgebra.single (1, .ofAdd 1) 1 := by
  rw [biPolyToGroupAlgebra_def, MvPolynomial.aeval_X]
  rfl

private def finTwoProdMulEquiv (p : ℕ) :
    (Fin 2 → Multiplicative (ZMod p)) ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod p) where
  toFun f := (f 0, f 1)
  invFun xy := ![xy.1, xy.2]
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv xy := rfl
  map_mul' f g := rfl

private theorem biPolyToGroupAlgebra_eq_domCongr_comp (p : ℕ) :
    biPolyToGroupAlgebra p =
      (MonoidAlgebra.domCongr ℤ ℤ (finTwoProdMulEquiv p)).toAlgHom.comp
        (evalGroupAlgebra 2 p) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change biPolyToGroupAlgebra p (MvPolynomial.X 0) =
      MonoidAlgebra.domCongr ℤ ℤ (finTwoProdMulEquiv p) (evalGroupAlgebra 2 p (MvPolynomial.X 0))
    rw [biPolyToGroupAlgebra_X_zero, evalGroupAlgebra_X, MonoidAlgebra.domCongr_single]
    rfl
  · change biPolyToGroupAlgebra p (MvPolynomial.X 1) =
      MonoidAlgebra.domCongr ℤ ℤ (finTwoProdMulEquiv p) (evalGroupAlgebra 2 p (MvPolynomial.X 1))
    rw [biPolyToGroupAlgebra_X_one, evalGroupAlgebra_X, MonoidAlgebra.domCongr_single]
    rfl

/-- `PaperLib.MvPolynomial.biPolyToGroupAlgebra` is surjective onto
`MonoidAlgebra ℤ (Multiplicative (ZMod p) × Multiplicative (ZMod p))`. -/
theorem biPolyToGroupAlgebra_surjective (p : ℕ) [NeZero p] :
    Function.Surjective (biPolyToGroupAlgebra p) := by
  rw [biPolyToGroupAlgebra_eq_domCongr_comp]
  exact (MonoidAlgebra.domCongr ℤ ℤ (finTwoProdMulEquiv p)).surjective.comp
    (evalGroupAlgebra_surjective 2 p)

/-- The integral group determinant of the image of `F : MvPolynomial (Fin 2) ℤ` under
`PaperLib.MvPolynomial.biPolyToGroupAlgebra p`. -/
noncomputable def biPolyGroupDet (p : ℕ) [NeZero p] (F : MvPolynomial (Fin 2) ℤ) : ℤ :=
  PaperLib.MonoidAlgebra.groupDet (biPolyToGroupAlgebra p F)

/-- Definitional expansion of `PaperLib.MvPolynomial.biPolyGroupDet`. -/
theorem biPolyGroupDet_def (p : ℕ) [NeZero p] (F : MvPolynomial (Fin 2) ℤ) :
    biPolyGroupDet p F = PaperLib.MonoidAlgebra.groupDet (biPolyToGroupAlgebra p F) := by
  rfl

/-- `PaperLib.MvPolynomial.biPolyGroupDet` sends `1` to `1`. -/
@[simp]
theorem biPolyGroupDet_one (p : ℕ) [NeZero p] :
    biPolyGroupDet p 1 = 1 := by
  rw [biPolyGroupDet_def, map_one, PaperLib.MonoidAlgebra.groupDet_one]

/-- `PaperLib.MvPolynomial.biPolyGroupDet` is multiplicative. -/
@[simp]
theorem biPolyGroupDet_mul (p : ℕ) [NeZero p] (F₁ F₂ : MvPolynomial (Fin 2) ℤ) :
    biPolyGroupDet p (F₁ * F₂) = biPolyGroupDet p F₁ * biPolyGroupDet p F₂ := by
  rw [biPolyGroupDet_def, map_mul, PaperLib.MonoidAlgebra.groupDet_mul, biPolyGroupDet_def,
    biPolyGroupDet_def]

/-- `PaperLib.MvPolynomial.biPolyGroupDet` preserves natural-number powers. -/
@[simp]
theorem biPolyGroupDet_pow (p : ℕ) [NeZero p] (F : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    biPolyGroupDet p (F ^ k) = biPolyGroupDet p F ^ k := by
  rw [biPolyGroupDet_def, map_pow, PaperLib.MonoidAlgebra.groupDet_pow, biPolyGroupDet_def]

/-- For odd `p`, negating `F` negates `PaperLib.MvPolynomial.biPolyGroupDet p F`. -/
theorem biPolyGroupDet_neg {p : ℕ} [NeZero p] (hp : Odd p) (F : MvPolynomial (Fin 2) ℤ) :
    biPolyGroupDet p (-F) = -biPolyGroupDet p F := by
  rw [biPolyGroupDet_def, map_neg, PaperLib.MonoidAlgebra.groupDet_neg, biPolyGroupDet_def]
  have hcard :
      Odd (Fintype.card (Multiplicative (ZMod p) × Multiplicative (ZMod p))) := by
    simpa [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card] using hp.mul hp
  rw [hcard.neg_one_pow, neg_one_mul]

/-- `PaperLib.MvPolynomial.biPolyGroupDet p F` agrees with
`PaperLib.MvPolynomial.elemAbelianGroupDet 2 p F`. -/
theorem biPolyGroupDet_eq_elemAbelianGroupDet (p : ℕ) [NeZero p]
    (F : MvPolynomial (Fin 2) ℤ) :
    biPolyGroupDet p F = elemAbelianGroupDet 2 p F := by
  rw [biPolyGroupDet_def, elemAbelianGroupDet_def, PaperLib.MonoidAlgebra.groupDet_def,
    PaperLib.MonoidAlgebra.groupDet_def, biPolyToGroupAlgebra_eq_domCongr_comp]
  have hcoeff (h : Multiplicative (ZMod p) × Multiplicative (ZMod p)) :
      ((MonoidAlgebra.domCongr ℤ ℤ (finTwoProdMulEquiv p) (evalGroupAlgebra 2 p F)).coeff h) =
        (evalGroupAlgebra 2 p F).coeff ((finTwoProdMulEquiv p).symm h) :=
    MonoidAlgebra.coeff_domCongr (finTwoProdMulEquiv p) (evalGroupAlgebra 2 p F) h
  change PaperLib.Group.groupDet
      (fun h ↦ (MonoidAlgebra.domCongr ℤ ℤ (finTwoProdMulEquiv p)
        (evalGroupAlgebra 2 p F)).coeff h) = _
  simp_rw [hcoeff]
  exact PaperLib.Group.groupDet_congr (finTwoProdMulEquiv p)
    (fun g ↦ (evalGroupAlgebra 2 p F).coeff g)

/-- The integral group determinant image of `Multiplicative (ZMod p) × Multiplicative (ZMod p)`
equals the range of `PaperLib.MvPolynomial.biPolyGroupDet p`. -/
theorem intGroupDetImage_prod_zmod_eq_range (p : ℕ) [NeZero p] :
    PaperLib.Group.intGroupDetImage (Multiplicative (ZMod p) × Multiplicative (ZMod p)) =
      Set.range (biPolyGroupDet p) := by
  rw [← PaperLib.Group.intGroupDetImage_congr (finTwoProdMulEquiv p),
    intGroupDetImage_fin_elemAbelian_eq_range]
  ext d
  simp [biPolyGroupDet_eq_elemAbelianGroupDet]

/-- Evaluation of `PaperLib.MvPolynomial.biPolyGroupDet p F` in a characteristic-zero field `K`
containing a primitive `p`-th root of unity `ζ` as a double product over `Fin p × Fin p`. -/
theorem intCast_biPolyGroupDet_eq_prod_of_isPrimitiveRoot {p : ℕ} [NeZero p] {K : Type*}
    [Field K] [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) (F : MvPolynomial (Fin 2) ℤ) :
    ((biPolyGroupDet p F : ℤ) : K) =
      ∏ i : Fin p, ∏ j : Fin p, MvPolynomial.aeval ![ζ ^ (i : ℕ), ζ ^ (j : ℕ)] F := by
  rw [biPolyGroupDet_eq_elemAbelianGroupDet,
    intCast_elemAbelianGroupDet_eq_prod_of_isPrimitiveRoot hζ F]
  let e : (Fin 2 → Fin p) ≃ Fin p × Fin p :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun ij ↦ ![ij.1, ij.2]
      left_inv := fun v ↦ by
        ext i
        fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.prod_equiv e _ (fun ij ↦ MvPolynomial.aeval ![ζ ^ (ij.1 : ℕ), ζ ^ (ij.2 : ℕ)] F)]
  · rw [Fintype.prod_prod_type]
  · intro v
    refine congrArg (fun f ↦ MvPolynomial.aeval f F) (funext fun k ↦ ?_)
    fin_cases k <;> rfl

/-- Complex specialization of
`PaperLib.MvPolynomial.intCast_biPolyGroupDet_eq_prod_of_isPrimitiveRoot` at
`ζ = Complex.exp (2 * Real.pi * Complex.I / p)`. -/
theorem intCast_biPolyGroupDet_eq_prod_complex {p : ℕ} [NeZero p]
    (F : MvPolynomial (Fin 2) ℤ) :
    ((biPolyGroupDet p F : ℤ) : ℂ) =
      ∏ i : Fin p, ∏ j : Fin p,
        MvPolynomial.aeval
          ![Complex.exp (2 * Real.pi * Complex.I / p) ^ (i : ℕ),
            Complex.exp (2 * Real.pi * Complex.I / p) ^ (j : ℕ)] F :=
  intCast_biPolyGroupDet_eq_prod_of_isPrimitiveRoot
    (Complex.isPrimitiveRoot_exp p (NeZero.ne p)) F

end BiPoly

section Witnesses

/-- Group determinant of a constant bivariate polynomial `C c` over
`Multiplicative (ZMod p) × Multiplicative (ZMod p)`. -/
theorem biPolyGroupDet_const (p : ℕ) [NeZero p] (c : ℤ) :
    biPolyGroupDet p (MvPolynomial.C c) = c ^ (p ^ 2) := by
  rw [biPolyGroupDet_def, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one, PaperLib.MonoidAlgebra.groupDet_single_one]
  simp [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, sq]

/-- Concrete witness: `biPolyGroupDet 3 (C 2) = 512`. -/
theorem biPolyGroupDet_const_two :
    biPolyGroupDet 3 (MvPolynomial.C 2) = 512 := by
  rw [biPolyGroupDet_const]
  norm_num

/-- Concrete vanishing witness: `biPolyGroupDet 3 (1 - X 0) = 0`. -/
theorem biPolyGroupDet_one_sub_X_zero_three :
    biPolyGroupDet 3 (1 - MvPolynomial.X 0) = 0 := by
  apply Int.cast_injective (α := ℂ)
  rw [intCast_biPolyGroupDet_eq_prod_complex, Int.cast_zero]
  refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
  refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
  simp

/-- Concrete non-trivial witness via Dedekind factorization: `biPolyGroupDet 3 (1 + X 0) = 8`. -/
theorem biPolyGroupDet_one_add_X_zero_three :
    biPolyGroupDet 3 (1 + MvPolynomial.X 0) = 8 := by
  apply Int.cast_injective (α := ℂ)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hcycl : 1 + ζ + ζ ^ 2 = 0 := by
    have hsum := hζ.geom_sum_eq_zero (by decide)
    simpa [Finset.sum_range_succ, add_assoc] using hsum
  have hpow3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have hrow (j : Fin 3) :
      ∏ i : Fin 3, (1 + ζ ^ (i : ℕ)) = 2 := by
    rw [Fin.prod_univ_three]
    have h12 : (1 + ζ ^ 1) * (1 + ζ ^ 2) = 1 := by
      have ha : 1 + ζ ^ 1 = -(ζ ^ 2) := by linear_combination hcycl
      have hb : 1 + ζ ^ 2 = -ζ := by linear_combination hcycl
      rw [ha, hb]
      calc
        (-(ζ ^ 2)) * (-ζ) = ζ ^ 3 := by ring
        _ = 1 := hpow3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero]
    rw [mul_assoc, h12, mul_one]
    norm_num
  rw [intCast_biPolyGroupDet_eq_prod_complex]
  have heval :
      (∏ i : Fin 3, ∏ j : Fin 3,
          MvPolynomial.aeval ![ζ ^ (i : ℕ), ζ ^ (j : ℕ)]
            (1 + MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)) =
        ∏ j : Fin 3, ∏ i : Fin 3, (1 + ζ ^ (i : ℕ)) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  have hnat3 : Complex.exp (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)) = ζ := by
    norm_num [ζ]
  simp_rw [hnat3]
  rw [heval]
  simp_rw [hrow 0]
  norm_num

end Witnesses

end PaperLib.MvPolynomial
