module

public import PaperLib.Algebra.QuadraticAlgebra.Polynomial
public import PaperLib.FieldTheory.OrderedField.EuclideanField.Basic
public import PaperLib.FieldTheory.IsRealClosed.RealClosure

import PaperLib.FieldTheory.QuadraticForm.Springer.OddDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality
import TauCeti.Algebra.Order.Ring.Ordering.Map
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Odd-Degree Permanence, Complexification, and Artin–Schreier Closure

This module builds on `PaperLib.FieldTheory.OrderedField.EuclideanField.Basic` to develop
odd-degree permanence of formal reality, explicit complexification of Euclidean fields via
`E[X]/(X^2 + 1)`, `QuadraticAlgebra E (-1) 0`, and `IntermediateField.adjoin E {i}`,
Artin–Schreier algebraic closure under odd-degree polynomial roots, and separating examples:

1. **Odd-degree extensions preserve formal reality
   (`PaperLib.Field.isFormallyReal_of_odd_finrank`)**:
   applying Springer's odd-degree anisotropy theorem to the `n`-dimensional diagonal unit quadratic
   form `n⟨1⟩` shows that every finite odd-degree extension `K / F` of a formally real field `F`
   remains formally real.
2. **Complexification and Artin–Schreier algebraic closure**:
   constructs canonical `R`-algebra / `E`-algebra isomorphisms
   `PaperLib.QuadraticAlgebra.adjoinRootXSqAddOneEquiv` and
   `PaperLib.QuadraticAlgebra.adjoinEquivOfSqEqNegOne`, characterizes irreducibility of `X^2 + 1`
   via `¬ IsSquare (-1 : K)` (`PaperLib.Polynomial.irreducible_X_sq_add_one_iff`), proves that over
   any Euclidean field `E` the extensions `QuadraticAlgebra E (-1) 0`,
   `AdjoinRoot (X ^ 2 + 1 : E[X])`, and `IntermediateField.adjoin E ({i} : Set K)` (for
   `i ^ 2 = -1`) are quadratically closed, and proves that if every odd-degree polynomial in `E[X]`
   has a root in `E`, then `E` is real closed and all three complexifications are algebraically
   closed.
3. **Non-vacuity and separating examples**:
   concrete examples on `ℝ`, `algebraicClosure ℚ ℝ`, `ℚ`, `QuadraticAlgebra ℚ 2 0`, and `ℂ`.

## Main declarations

- `PaperLib.Field.isFormallyReal_of_odd_finrank`.
- `PaperLib.QuadraticAlgebra.adjoinRootXSqAddOneEquiv`,
  `PaperLib.QuadraticAlgebra.adjoinRootXSqAddOneEquiv_def`,
  `PaperLib.QuadraticAlgebra.adjoinRootXSqAddOneEquiv_root`,
  `PaperLib.QuadraticAlgebra.adjoinRootXSqAddOneEquiv_mk`,
  `PaperLib.QuadraticAlgebra.adjoinRootXSqAddOneEquiv_symm_apply`,
  `PaperLib.QuadraticAlgebra.adjoinRootXSqAddOneEquiv_symm_omega`.
- `PaperLib.QuadraticAlgebra.adjoinEquivOfSqEqNegOne`,
  `PaperLib.QuadraticAlgebra.adjoinEquivOfSqEqNegOne_def`,
  `PaperLib.QuadraticAlgebra.adjoinEquivOfSqEqNegOne_apply_coe`,
  `PaperLib.QuadraticAlgebra.adjoinEquivOfSqEqNegOne_omega`,
  `PaperLib.QuadraticAlgebra.adjoinEquivOfSqEqNegOne_symm_gen`,
  `PaperLib.QuadraticAlgebra.adjoinEquivOfSqEqNegOne_symm_mk`,
  `PaperLib.QuadraticAlgebra.adjoinEquivOfSqEqNegOne_symm_apply_coe`,
  `PaperLib.QuadraticAlgebra.mem_adjoin_singleton_iff_of_sq_eq_neg_one`.
- `PaperLib.Polynomial.irreducible_X_sq_add_one_iff`,
  `PaperLib.Polynomial.irreducible_X_sq_add_one_of_not_isSquare_neg_one`.
- `PaperLib.Field.IsEuclideanField.irreducible_X_sq_add_one`,
  `PaperLib.Field.IsEuclideanField.instFactIrreducibleXSqAddOne`,
  `PaperLib.Field.IsEuclideanField.isField_quadraticAlgebra`,
  `PaperLib.Field.IsEuclideanField.isQuadraticallyClosed_quadraticAlgebra`,
  `PaperLib.Field.IsEuclideanField.isQuadraticallyClosed_adjoinRoot`,
  `PaperLib.Field.IsEuclideanField.isQuadraticallyClosed_adjoin`,
  `PaperLib.Field.IsEuclideanField.isRealClosed_of_forall_odd_natDegree_exists_isRoot`,
  `PaperLib.Field.IsEuclideanField.isAlgClosed_quadraticAlgebra_of_odd_roots`,
  `PaperLib.Field.IsEuclideanField.isAlgClosed_adjoinRoot_of_odd_roots`,
  `PaperLib.Field.IsEuclideanField.isAlgClosed_adjoin_of_odd_roots`.
- `PaperLib.Field.IsEuclideanField.real_isEuclideanField_and_algClosed`,
  `PaperLib.Field.IsEuclideanField.algebraicClosure_rat_real_euclidean`,
  `PaperLib.Field.IsEuclideanField.rat_formallyReal_unique_ordering_and_not_euclidean`,
  `PaperLib.Field.IsEuclideanField.quadSqrtTwo_formallyReal_two_orderings_and_not_euclidean`,
  `PaperLib.Field.IsEuclideanField.complex_quadClosed_oddRoots_and_not_euclidean`.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  Amer. Math. Soc. (2005), `doi:10.1090/gsm/067`.
* R. Elman, N. Karpenko & A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56, Amer. Math. Soc., Providence, RI (2008),
  `doi:10.1090/coll/056`, ISBN 978-0-8218-4329-1, MR2427530.
* E. Artin & O. Schreier, *Algebraische Konstruktion reeller Körper*, Abh. Math. Sem. Univ.
  Hamburg 5 (1927), 85–99, `doi:10.1007/bf02952512`.
* E. Artin & O. Schreier, *Eine Kennzeichnung der reell abgeschlossenen Körper*, Abh. Math. Sem.
  Univ. Hamburg 5 (1927), 225–231, `doi:10.1007/bf02952522`.
* S. Lang, *Algebra*, Revised 3rd ed., Springer, New York, NY (2002),
  `doi:10.1007/978-1-4613-0041-0`, ISBN 978-0-387-95385-4.
-/

public section

open _root_.Polynomial

namespace PaperLib

/-! ### 1. Odd-degree permanence of formal reality -/

section OddDegreeFormallyReal

open scoped TensorProduct

private lemma polar_weightedSumSquares_single {F : Type*} [Field F] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) :
    QuadraticMap.polar (QuadraticMap.weightedSumSquares F (fun _ : Fin n ↦ (1 : F)))
      (Pi.single i (1 : F)) (Pi.single j (1 : F)) = 0 := by
  classical
  simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, one_mul,
    Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hij.symm]
    · simp [hki, hkj]

private lemma anisotropic_weightedSumSquares_one {F : Type*} [Field F] [IsFormallyReal F] (n : ℕ) :
    (QuadraticMap.weightedSumSquares F (fun _ : Fin n ↦ (1 : F))).Anisotropic := by
  intro v hv
  have hsum : ∀ s : Finset (Fin n), ∑ i ∈ s, v i * v i = 0 → ∀ i ∈ s, v i = 0 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => intro _ hi; exact absurd hi (Finset.notMem_empty _)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha] at hs
      have h1 : v a * v a = 0 :=
        IsFormallyReal.eq_zero_of_add_right (.mul_self (v a)) (.sum_mul_self s v) hs
      have h2 : ∑ i ∈ s, v i * v i = 0 :=
        IsFormallyReal.eq_zero_of_add_left (.mul_self (v a)) (.sum_mul_self s v) hs
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact mul_self_eq_zero.mp h1
      · exact ih h2 i his
  rw [QuadraticMap.weightedSumSquares_apply] at hv
  simp only [smul_eq_mul, one_mul] at hv
  ext i
  exact hsum Finset.univ hv i (Finset.mem_univ i)

private lemma eval_charFreeBaseChange_weightedSumSquares_sum {F K : Type*} [Field F] [Field K]
    [Algebra F K] {n : ℕ} (v : Fin n → K) :
    QuadraticForm.charFreeBaseChange K
        (QuadraticMap.weightedSumSquares F (fun _ : Fin n ↦ (1 : F)))
        (∑ i : Fin n, (v i) ⊗ₜ[F] Pi.single i (1 : F)) =
      ∑ i : Fin n, v i ^ 2 := by
  classical
  let Q : QuadraticForm F (Fin n → F) := QuadraticMap.weightedSumSquares F (fun _ : Fin n ↦ (1 : F))
  let t : Fin n → K ⊗[F] (Fin n → F) := fun i ↦ (v i) ⊗ₜ[F] Pi.single i (1 : F)
  rw [QuadraticMap.map_sum]
  have hoff : (∑ ij ∈ Finset.univ.sym2 with ¬ij.IsDiag,
      QuadraticMap.polarSym2 (QuadraticForm.charFreeBaseChange K Q) (Sym2.map t ij)) = 0 := by
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_filter] at hij
    rcases ij with ⟨i, j⟩
    have hij_ne : i ≠ j := by simpa only [Sym2.mk_isDiag_iff] using hij.2
    have hpol : QuadraticMap.polar Q (Pi.single i (1 : F)) (Pi.single j (1 : F)) = 0 :=
      polar_weightedSumSquares_single hij_ne
    change QuadraticMap.polarSym2 (QuadraticForm.charFreeBaseChange K Q) (s(t i, t j)) = 0
    rw [QuadraticMap.polarSym2_sym2Mk]
    have hp := QuadraticForm.polar_charFreeBaseChange_tmul (Q := Q)
      (v i) (v j) (Pi.single i 1) (Pi.single j 1)
    dsimp [t]
    rw [hp, hpol, zero_smul]
  rw [hoff, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change QuadraticForm.charFreeBaseChange K Q ((v i) ⊗ₜ[F] Pi.single i (1 : F)) = v i ^ 2
  rw [QuadraticForm.charFreeBaseChange_tmul]
  have hqi : Q (Pi.single i (1 : F)) = 1 := by
    simp only [Q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, one_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hqi, one_smul]

/-- Every finite odd-degree extension `K / F` of a formally real field `F` is formally real
(proved via Springer's odd-degree anisotropy theorem applied to `n⟨1⟩`). -/
theorem Field.isFormallyReal_of_odd_finrank {F K : Type*} [Field F] [IsFormallyReal F]
    [Field K] [Algebra F K] (hodd : Odd (Module.finrank F K)) :
    IsFormallyReal K := by
  classical
  have : FiniteDimensional F K := Module.finite_of_finrank_pos hodd.pos
  by_contra hnot
  have hnsr : ¬ IsSemireal K := fun h ↦ hnot (_root_.Field.isFormallyReal_iff_isSemireal.mpr h)
  have hneg : IsSumSq (-1 : K) := by
    by_contra hc
    exact hnsr (IsSemireal.of_not_isSumSq_neg_one hc)
  obtain ⟨m, -, f, hf⟩ := Ring.exists_pos_mem_sumSqBounded_of_isSumSq hneg
  let n : ℕ := m + 1
  let v : Fin n → K := Fin.cons 1 f
  have hv_sum : ∑ i : Fin n, v i ^ 2 = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [v, Fin.cons_zero, Fin.cons_succ, one_pow]
    linear_combination -hf
  let Q : QuadraticForm F (Fin n → F) := QuadraticMap.weightedSumSquares F (fun _ : Fin n ↦ (1 : F))
  have hQan : Q.Anisotropic := anisotropic_weightedSumSquares_one n
  have hQKan : (QuadraticForm.charFreeBaseChange K Q).Anisotropic :=
    (QuadraticForm.anisotropic_charFreeBaseChange_iff_of_odd_finrank hodd).mpr hQan
  let z : K ⊗[F] (Fin n → F) := ∑ i : Fin n, (v i) ⊗ₜ[F] Pi.single i (1 : F)
  have hz_eval : QuadraticForm.charFreeBaseChange K Q z = 0 :=
    (eval_charFreeBaseChange_weightedSumSquares_sum v).trans hv_sum
  have hz0 : z = 0 := hQKan z hz_eval
  let proj0 : K →ₗ[F] (Fin n → F) →ₗ[F] K :=
    { toFun := fun k ↦
        { toFun := fun u ↦ k * algebraMap F K (u 0)
          map_add' := fun u w ↦ by simp [mul_add]
          map_smul' := fun r u ↦ by simp [Algebra.smul_def]; ring }
      map_add' := fun k₁ k₂ ↦ by ext u; simp [add_mul]
      map_smul' := fun r k ↦ by ext u; simp [Algebra.smul_def]; ring }
  have hval : TensorProduct.lift proj0 z = (1 : K) := by
    dsimp [z]
    rw [map_sum]
    simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, proj0]
    rw [Finset.sum_eq_single 0]
    · simp [v]
    · intro i _ hi0
      simp [hi0.symm]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have hzero : TensorProduct.lift proj0 z = (0 : K) := by rw [hz0, map_zero]
  exact one_ne_zero (hval.symm.trans hzero)

end OddDegreeFormallyReal

/-! ### 2. Complexification and Artin–Schreier algebraic closure -/

section ComplexificationAndAlgebraicClosure

namespace QuadraticAlgebra

open _root_.QuadraticAlgebra

private theorem aeval_omega_X_sq_add_one (R : Type*) [CommRing R] :
    aeval (ω : _root_.QuadraticAlgebra R (-1) 0) (X ^ 2 + 1 : R[X]) = 0 := by
  have hdef : defPoly (-1 : R) 0 = X ^ 2 + 1 := by
    rw [defPoly_def, map_zero, zero_mul, sub_zero, map_neg, map_one, sub_neg_eq_add]
  rw [← hdef]
  exact aeval_omega_defPoly

private theorem aeval_omega_C_add_C_mul_X {R : Type*} [CommRing R] (x y : R) :
    aeval (ω : _root_.QuadraticAlgebra R (-1) 0) (C x + C y * X) = ⟨x, y⟩ := by
  ext <;> simp

/-- Canonical `R`-algebra isomorphism
`AdjoinRoot (X ^ 2 + 1 : R[X]) ≃ₐ[R] QuadraticAlgebra R (-1) 0` over any commutative ring `R`,
sending `AdjoinRoot.root (X ^ 2 + 1)` to `ω`. -/
@[expose]
noncomputable def adjoinRootXSqAddOneEquiv (R : Type*) [CommRing R] :
    AdjoinRoot (X ^ 2 + 1 : R[X]) ≃ₐ[R] _root_.QuadraticAlgebra R (-1) 0 :=
  let f := AdjoinRoot.liftAlgHom (X ^ 2 + 1) (Algebra.ofId R (_root_.QuadraticAlgebra R (-1) 0)) ω
    (by simpa [aeval_def] using aeval_omega_X_sq_add_one R)
  { toFun := f
    invFun := fun z ↦ AdjoinRoot.mk (X ^ 2 + 1) (C z.re + C z.im * X)
    left_inv := fun x ↦ by
      induction x using AdjoinRoot.induction_on with
      | ih p =>
        have hdef : defPoly (-1 : R) 0 = X ^ 2 + 1 := by
          rw [defPoly_def, map_zero, zero_mul, sub_zero, map_neg, map_one, sub_neg_eq_add]
        have hf : f (AdjoinRoot.mk (X ^ 2 + 1) p) =
            aeval (ω : _root_.QuadraticAlgebra R (-1) 0) p := by
          rw [AdjoinRoot.liftAlgHom_mk, aeval_def]
          rfl
        rw [hf, AdjoinRoot.mk_eq_mk, ← hdef, ← aeval_omega_eq_zero_iff, map_sub,
          aeval_omega_C_add_C_mul_X, mk_eta, sub_self]
    right_inv := fun z ↦ by
      have hf : f (AdjoinRoot.mk (X ^ 2 + 1) (C z.re + C z.im * X)) =
          aeval (ω : _root_.QuadraticAlgebra R (-1) 0) (C z.re + C z.im * X) := by
        rw [AdjoinRoot.liftAlgHom_mk, aeval_def]
        rfl
      rw [hf, aeval_omega_C_add_C_mul_X]
    map_mul' := f.map_mul
    map_add' := f.map_add
    commutes' := f.commutes }

/-- Explicit forward `AlgHom` formula for `PaperLib.QuadraticAlgebra.adjoinRootXSqAddOneEquiv`. -/
theorem adjoinRootXSqAddOneEquiv_def (R : Type*) [CommRing R]
    (x : AdjoinRoot (X ^ 2 + 1 : R[X])) :
    adjoinRootXSqAddOneEquiv R x =
      AdjoinRoot.liftAlgHom (X ^ 2 + 1) (Algebra.ofId R (_root_.QuadraticAlgebra R (-1) 0)) ω
        (by simpa [aeval_def] using aeval_omega_X_sq_add_one R) x :=
  rfl

/-- `adjoinRootXSqAddOneEquiv R` sends `AdjoinRoot.root (X ^ 2 + 1)` to `ω`. -/
@[simp, grind =]
theorem adjoinRootXSqAddOneEquiv_root (R : Type*) [CommRing R] :
    adjoinRootXSqAddOneEquiv R (AdjoinRoot.root (X ^ 2 + 1)) = ω := by
  simp [adjoinRootXSqAddOneEquiv_def]

/-- `adjoinRootXSqAddOneEquiv R` sends the coset of `p : R[X]` to `aeval ω p`. -/
@[simp, grind =]
theorem adjoinRootXSqAddOneEquiv_mk (R : Type*) [CommRing R] (p : R[X]) :
    adjoinRootXSqAddOneEquiv R (AdjoinRoot.mk (X ^ 2 + 1) p) =
      aeval (ω : _root_.QuadraticAlgebra R (-1) 0) p := by
  rw [adjoinRootXSqAddOneEquiv_def, AdjoinRoot.liftAlgHom_mk, aeval_def]
  rfl

/-- The inverse of `adjoinRootXSqAddOneEquiv R` sends `z` to the coset of `C z.re + C z.im * X`.
-/
@[simp, grind =]
theorem adjoinRootXSqAddOneEquiv_symm_apply (R : Type*) [CommRing R]
    (z : _root_.QuadraticAlgebra R (-1) 0) :
    (adjoinRootXSqAddOneEquiv R).symm z = AdjoinRoot.mk (X ^ 2 + 1) (C z.re + C z.im * X) :=
  rfl

/-- The inverse of `adjoinRootXSqAddOneEquiv R` sends `ω` to `AdjoinRoot.root (X ^ 2 + 1)`. -/
theorem adjoinRootXSqAddOneEquiv_symm_omega (R : Type*) [CommRing R] :
    (adjoinRootXSqAddOneEquiv R).symm ω = AdjoinRoot.root (X ^ 2 + 1) := by
  simp

/-- Canonical `E`-algebra isomorphism
`QuadraticAlgebra E (-1) 0 ≃ₐ[E] IntermediateField.adjoin E ({i} : Set K)` for any field
extension `K / E` in which `-1` is not a square in `E` and `i ^ 2 = -1` in `K`, sending `ω` to the
adjoined generator `i`. -/
@[expose]
noncomputable def adjoinEquivOfSqEqNegOne {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hneg : ¬ IsSquare (-1 : E)) {i : K} (hi : i ^ 2 = -1) :
    _root_.QuadraticAlgebra E (-1) 0 ≃ₐ[E] IntermediateField.adjoin E ({i} : Set K) :=
  let : Fact (¬ IsSquare (-1 : E)) := ⟨hneg⟩
  let f : _root_.QuadraticAlgebra E (-1) 0 →ₐ[E] K := lift ⟨i, by rw [← sq, hi]; simp⟩
  have hrange : f.fieldRange = IntermediateField.adjoin E ({i} : Set K) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.mpr ?_)
    · rw [← IntermediateField.toSubalgebra_le_toSubalgebra, AlgHom.fieldRange_toSubalgebra,
        range_lift]
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr
        (IntermediateField.mem_adjoin_simple_self E i))
    · exact Set.singleton_subset_iff.mpr ⟨ω, by simp [f]⟩
  f.equivFieldRange.trans (IntermediateField.equivOfEq hrange)

/-- Explicit subtype formula for `PaperLib.QuadraticAlgebra.adjoinEquivOfSqEqNegOne`. -/
theorem adjoinEquivOfSqEqNegOne_def {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hneg : ¬ IsSquare (-1 : E)) {i : K} (hi : i ^ 2 = -1)
    (z : _root_.QuadraticAlgebra E (-1) 0) :
    adjoinEquivOfSqEqNegOne hneg hi z =
      ⟨algebraMap E K z.re + algebraMap E K z.im * i,
        add_mem (IntermediateField.algebraMap_mem _ _)
          (mul_mem (IntermediateField.algebraMap_mem _ _)
            (IntermediateField.mem_adjoin_simple_self E i))⟩ := by
  apply Subtype.ext
  simp [adjoinEquivOfSqEqNegOne, Algebra.smul_def]

/-- Coercing `adjoinEquivOfSqEqNegOne hneg hi z` to `K` gives
`algebraMap E K z.re + algebraMap E K z.im * i`. -/
@[simp, grind =]
theorem adjoinEquivOfSqEqNegOne_apply_coe {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hneg : ¬ IsSquare (-1 : E)) {i : K} (hi : i ^ 2 = -1)
    (z : _root_.QuadraticAlgebra E (-1) 0) :
    ((adjoinEquivOfSqEqNegOne hneg hi z : IntermediateField.adjoin E ({i} : Set K)) : K) =
      algebraMap E K z.re + algebraMap E K z.im * i := by
  rw [adjoinEquivOfSqEqNegOne_def]

/-- `adjoinEquivOfSqEqNegOne hneg hi` sends `ω` to `IntermediateField.AdjoinSimple.gen E i`. -/
@[simp, grind =]
theorem adjoinEquivOfSqEqNegOne_omega {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hneg : ¬ IsSquare (-1 : E)) {i : K} (hi : i ^ 2 = -1) :
    adjoinEquivOfSqEqNegOne hneg hi ω = IntermediateField.AdjoinSimple.gen E i := by
  apply Subtype.ext
  simp

/-- The inverse of `adjoinEquivOfSqEqNegOne hneg hi` sends
`IntermediateField.AdjoinSimple.gen E i` to `ω`. -/
@[simp, grind =]
theorem adjoinEquivOfSqEqNegOne_symm_gen {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hneg : ¬ IsSquare (-1 : E)) {i : K} (hi : i ^ 2 = -1) :
    (adjoinEquivOfSqEqNegOne hneg hi).symm (IntermediateField.AdjoinSimple.gen E i) = ω := by
  rw [AlgEquiv.symm_apply_eq, adjoinEquivOfSqEqNegOne_omega]

/-- The inverse of `adjoinEquivOfSqEqNegOne hneg hi` sends
`algebraMap E K a + algebraMap E K b * i` to `⟨a, b⟩`. -/
@[simp, grind =]
theorem adjoinEquivOfSqEqNegOne_symm_mk {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hneg : ¬ IsSquare (-1 : E)) {i : K} (hi : i ^ 2 = -1) (a b : E)
    (h : algebraMap E K a + algebraMap E K b * i ∈
      IntermediateField.adjoin E ({i} : Set K)) :
    (adjoinEquivOfSqEqNegOne hneg hi).symm
      ⟨algebraMap E K a + algebraMap E K b * i, h⟩ = ⟨a, b⟩ := by
  rw [AlgEquiv.symm_apply_eq, adjoinEquivOfSqEqNegOne_def]

/-- Expressing `x : IntermediateField.adjoin E ({i} : Set K)` via the coordinates of
`(adjoinEquivOfSqEqNegOne hneg hi).symm x`. -/
theorem adjoinEquivOfSqEqNegOne_symm_apply_coe {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hneg : ¬ IsSquare (-1 : E)) {i : K} (hi : i ^ 2 = -1)
    (x : IntermediateField.adjoin E ({i} : Set K)) :
    algebraMap E K ((adjoinEquivOfSqEqNegOne hneg hi).symm x).re +
      algebraMap E K ((adjoinEquivOfSqEqNegOne hneg hi).symm x).im * i = x := by
  simpa only [adjoinEquivOfSqEqNegOne_apply_coe] using
    congrArg Subtype.val ((adjoinEquivOfSqEqNegOne hneg hi).apply_symm_apply x)

/-- An element of `K` lies in `IntermediateField.adjoin E ({i} : Set K)` iff it has the form
`algebraMap E K a + algebraMap E K b * i`. -/
theorem mem_adjoin_singleton_iff_of_sq_eq_neg_one {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hneg : ¬ IsSquare (-1 : E)) {i : K} (hi : i ^ 2 = -1) (z : K) :
    z ∈ IntermediateField.adjoin E ({i} : Set K) ↔
      ∃ a b : E, z = algebraMap E K a + algebraMap E K b * i := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · let w := (adjoinEquivOfSqEqNegOne hneg hi).symm ⟨z, hz⟩
    refine ⟨w.re, w.im, ?_⟩
    simpa only [w] using (adjoinEquivOfSqEqNegOne_symm_apply_coe hneg hi ⟨z, hz⟩).symm
  · rintro ⟨a, b, rfl⟩
    exact add_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self E i))

end QuadraticAlgebra

namespace Polynomial

/-- Over any field `K`, `X ^ 2 + 1 : K[X]` is irreducible if and only if `-1` is not a square
in `K`. -/
theorem irreducible_X_sq_add_one_iff {K : Type*} [Field K] :
    Irreducible (X ^ 2 + 1 : K[X]) ↔ ¬ IsSquare (-1 : K) := by
  have hdeg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by rw [← C_1, natDegree_X_pow_add_C]
  refine ⟨fun hirr ⟨r, hr⟩ ↦ ?_, fun hneg ↦ ?_⟩
  · have hroot : (X ^ 2 + 1 : K[X]).IsRoot r := by
      rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one, sq, ← hr, neg_add_cancel]
    exact hirr.not_isRoot_of_natDegree_ne_one (by rw [hdeg]; decide) hroot
  · refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x hx ↦ ?_
    exact hneg ⟨x, by linear_combination -(by simpa [sq] using hx : x * x + 1 = 0)⟩

/-- Over any field `K` in which `-1` is not a square, `X ^ 2 + 1 : K[X]` is irreducible. -/
theorem irreducible_X_sq_add_one_of_not_isSquare_neg_one {K : Type*} [Field K]
    (hneg : ¬ IsSquare (-1 : K)) : Irreducible (X ^ 2 + 1 : K[X]) :=
  irreducible_X_sq_add_one_iff.mpr hneg

end Polynomial

namespace Field.IsEuclideanField

section Complexification

variable {E : Type*} [Field E] [IsEuclideanField E]

/-- Over any Euclidean field `E`, `X ^ 2 + 1` is irreducible in `E[X]`. -/
theorem irreducible_X_sq_add_one : Irreducible (X ^ 2 + 1 : E[X]) :=
  Polynomial.irreducible_X_sq_add_one_of_not_isSquare_neg_one not_isSquare_neg_one

/-- Over any Euclidean field `E`, `X ^ 2 + 1` satisfies `Fact (Irreducible (X ^ 2 + 1))`. -/
scoped instance instFactIrreducibleXSqAddOne : Fact (Irreducible (X ^ 2 + 1 : E[X])) :=
  ⟨irreducible_X_sq_add_one⟩

/-- Over any Euclidean field `E`, `QuadraticAlgebra E (-1) 0` (`E(√-1)`) is a field. -/
theorem isField_quadraticAlgebra : IsField (_root_.QuadraticAlgebra E (-1) 0) :=
  _root_.Field.toIsField _

/-- Over any Euclidean field `E`, `QuadraticAlgebra E (-1) 0` (`E(√-1)`) is quadratically closed.
-/
theorem isQuadraticallyClosed_quadraticAlgebra :
    Field.IsQuadraticallyClosed (_root_.QuadraticAlgebra E (-1) 0) := by
  let := linearOrder E
  have := isStrictOrderedRing E
  refine ⟨fun z ↦ _root_.QuadraticAlgebra.isSquare_of_forall_nonneg_isSquare z fun {a} ha ↦ ?_⟩
  exact nonneg_iff_isSquare.mp ha

/-- Over any Euclidean field `E`, `AdjoinRoot (X ^ 2 + 1 : E[X])` is quadratically closed. -/
theorem isQuadraticallyClosed_adjoinRoot :
    Field.IsQuadraticallyClosed (AdjoinRoot (X ^ 2 + 1 : E[X])) :=
  let := isQuadraticallyClosed_quadraticAlgebra (E := E)
  RingEquiv.isQuadraticallyClosed (QuadraticAlgebra.adjoinRootXSqAddOneEquiv E).symm.toRingEquiv

/-- Over any Euclidean field `E`, adjoining a square root `i` of `-1` in any extension field
`K / E` produces a quadratically closed intermediate field `E⟮i⟯`. -/
theorem isQuadraticallyClosed_adjoin {K : Type*} [Field K] [Algebra E K] {i : K}
    (hi : i ^ 2 = -1) :
    Field.IsQuadraticallyClosed (IntermediateField.adjoin E ({i} : Set K)) :=
  let := isQuadraticallyClosed_quadraticAlgebra (E := E)
  RingEquiv.isQuadraticallyClosed
    (QuadraticAlgebra.adjoinEquivOfSqEqNegOne not_isSquare_neg_one hi).toRingEquiv

/-- Any Euclidean field in which every odd-degree polynomial has a root is real closed. -/
theorem isRealClosed_of_forall_odd_natDegree_exists_isRoot
    (hodd : ∀ f : E[X], Odd f.natDegree → ∃ x : E, f.IsRoot x) : IsRealClosed E where
  isSquare_or_isSquare_neg := isSquare_or_isSquare_neg
  exists_isRoot_of_odd_natDegree := hodd _

/-- **Artin–Schreier algebraic closure**: if `E` is Euclidean and every odd-degree polynomial in
`E[X]` has a root in `E`, then `QuadraticAlgebra E (-1) 0` is algebraically closed. -/
theorem isAlgClosed_quadraticAlgebra_of_odd_roots
    (hodd : ∀ f : E[X], Odd f.natDegree → ∃ x : E, f.IsRoot x) :
    IsAlgClosed (_root_.QuadraticAlgebra E (-1) 0) :=
  have : IsRealClosed E := isRealClosed_of_forall_odd_natDegree_exists_isRoot hodd
  TauCeti.RealClosure.isAlgClosed_quadraticAlgebra

/-- If `E` is Euclidean and every odd-degree polynomial in `E[X]` has a root in `E`, then
`AdjoinRoot (X ^ 2 + 1 : E[X])` is algebraically closed. -/
theorem isAlgClosed_adjoinRoot_of_odd_roots
    (hodd : ∀ f : E[X], Odd f.natDegree → ∃ x : E, f.IsRoot x) :
    IsAlgClosed (AdjoinRoot (X ^ 2 + 1 : E[X])) :=
  have : IsAlgClosed (_root_.QuadraticAlgebra E (-1) 0) :=
    isAlgClosed_quadraticAlgebra_of_odd_roots hodd
  IsAlgClosed.of_ringEquiv (_root_.QuadraticAlgebra E (-1) 0) (AdjoinRoot (X ^ 2 + 1 : E[X]))
    (QuadraticAlgebra.adjoinRootXSqAddOneEquiv E).symm.toRingEquiv

/-- If `E` is Euclidean and every odd-degree polynomial in `E[X]` has a root in `E`, then
adjoining any square root `i` of `-1` in an extension field `K / E` produces an algebraically
closed intermediate field `E⟮i⟯`. -/
theorem isAlgClosed_adjoin_of_odd_roots {K : Type*} [Field K] [Algebra E K] {i : K}
    (hi : i ^ 2 = -1) (hodd : ∀ f : E[X], Odd f.natDegree → ∃ x : E, f.IsRoot x) :
    IsAlgClosed (IntermediateField.adjoin E ({i} : Set K)) := by
  have : IsAlgClosed (_root_.QuadraticAlgebra E (-1) 0) :=
    isAlgClosed_quadraticAlgebra_of_odd_roots hodd
  let e :=
    (QuadraticAlgebra.adjoinEquivOfSqEqNegOne (not_isSquare_neg_one (E := E)) hi).toRingEquiv
  refine IsAlgClosed.of_exists_root (IntermediateField.adjoin E ({i} : Set K)) fun p _ hp ↦ ?_
  have hpe : degree (p.map e.symm.toRingHom) ≠ 0 := by
    rw [degree_map]
    exact ne_of_gt (degree_pos_of_irreducible hp)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (k := _root_.QuadraticAlgebra E (-1) 0)
    (p.map e.symm.toRingHom) hpe
  refine ⟨e x, ?_⟩
  have heval : p.eval (e x) = e ((p.map e.symm.toRingHom).eval x) := by
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun y ↦ e.apply_symm_apply y
    calc
      p.eval (e x) = p.eval₂ (RingHom.id _) (e.toRingHom x) := by
        rw [eval₂_eq_eval_map, _root_.Polynomial.map_id]; rfl
      _ = p.eval₂ (e.toRingHom.comp e.symm.toRingHom) (e.toRingHom x) := by rw [hcomp]
      _ = e.toRingHom (p.eval₂ e.symm.toRingHom x) :=
        (hom_eval₂ p e.symm.toRingHom e.toRingHom x).symm
      _ = e ((p.map e.symm.toRingHom).eval x) := by rw [eval_map]; rfl
  rw [heval, IsRoot.def.mp hx, map_zero]

end Complexification

end Field.IsEuclideanField

end ComplexificationAndAlgebraicClosure

/-! ### 3. Non-vacuity and separating examples -/

section Witnesses

open scoped Cardinal

namespace Field.IsEuclideanField

/-- Positive example on `ℝ`: `ℝ` is Euclidean, its native `LinearOrder` coincides with
`PaperLib.Field.IsEuclideanField.linearOrder ℝ`, and `QuadraticAlgebra ℝ (-1) 0` as well as `ℂ` are
algebraically closed. -/
theorem real_isEuclideanField_and_algClosed :
    IsEuclideanField ℝ ∧
      (let : IsEuclideanField ℝ := of_isRealClosed
       (inferInstance : LinearOrder ℝ) = linearOrder ℝ) ∧
      IsAlgClosed (_root_.QuadraticAlgebra ℝ (-1) 0) ∧
      IsAlgClosed ℂ := by
  have : IsEuclideanField ℝ := of_isRealClosed
  have halg : IsAlgClosed (_root_.QuadraticAlgebra ℝ (-1) 0) :=
    isAlgClosed_quadraticAlgebra_of_odd_roots fun _ hf ↦
      IsRealClosed.exists_isRoot_of_odd_natDegree hf
  have halgC : IsAlgClosed ℂ :=
    IsAlgClosed.of_ringEquiv (_root_.QuadraticAlgebra ℝ (-1) 0) ℂ
      _root_.QuadraticAlgebra.equivComplex.toRingEquiv
  exact ⟨this, linearOrder_unique inferInstance inferInstance, halg, halgC⟩

private lemma exists_nonempty_bddAbove_not_isLUB_of_not_surj_real {K : Type*} [Field K]
    [IsEuclideanField K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : K →+* ℝ) (hnot_surj : ¬ Set.SurjOn f Set.univ Set.univ) :
    ∃ S : Set K, S.Nonempty ∧ BddAbove S ∧ ¬ ∃ m : K, IsLUB S m := by
  have hr : ∃ r : ℝ, ∀ x : K, f x ≠ r := by
    by_contra h
    push Not at h
    exact hnot_surj fun r _ ↦ let ⟨x, hx⟩ := h r; ⟨x, Set.mem_univ _, hx⟩
  obtain ⟨r, hr⟩ := hr
  have hf_mono : StrictMono f := by
    intro x y hxy
    have hpos : 0 < y - x := sub_pos.mpr hxy
    obtain ⟨s, hs⟩ := nonneg_iff_isSquare.mp hpos.le
    have hs_ne : s ≠ 0 := fun h0 ↦ hpos.ne' (by simpa [h0] using hs)
    have hfs_ne : f s ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors f f.injective (mem_nonZeroDivisors_of_ne_zero hs_ne)
    have hsub : f y - f x = f s * f s := by
      rw [← map_sub, hs, map_mul]
    have hdiff_pos : 0 < f y - f x := hsub ▸ mul_self_pos.mpr hfs_ne
    exact sub_pos.mp hdiff_pos
  refine ⟨{x : K | f x < r}, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := exists_int_lt r
    exact ⟨(n : K), by simpa using hn⟩
  · obtain ⟨n, hn⟩ := exists_int_gt r
    refine ⟨(n : K), fun x hx ↦ ?_⟩
    exact (hf_mono.le_iff_le).mp (le_of_lt (lt_trans hx (by simpa using hn)))
  · rintro ⟨m, hm_lub⟩
    rcases lt_trichotomy (f m) r with hlt | heq | hgt
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      let x : K := m + ((n : K) + 1)⁻¹
      have hxS : x ∈ {x : K | f x < r} := by
        change f x < r
        have hxR : f x = f m + ((n : ℝ) + 1)⁻¹ := by
          simp [x, map_add, map_inv₀]
        rw [hxR]
        simp only [one_div] at hn
        linarith
      have hx_le : x ≤ m := hm_lub.1 hxS
      have hlt_m : m < x := by
        rw [lt_add_iff_pos_right]
        exact inv_pos.mpr (by positivity)
      exact not_le_of_gt hlt_m hx_le
    · exact hr m heq
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      let u : K := m - ((n : K) + 1)⁻¹
      have hu_upper : u ∈ upperBounds {x : K | f x < r} := by
        intro x hx
        have hxR : f x < f u := by
          have huR : f u = f m - ((n : ℝ) + 1)⁻¹ := by
            simp [u, map_sub, map_add, map_inv₀]
          rw [huR]
          simp only [one_div] at hn
          have hfx : f x < r := hx
          linarith
        exact (hf_mono.le_iff_le).mp hxR.le
      have hm_le_u : m ≤ u := hm_lub.2 hu_upper
      have hu_lt_m : u < m := by
        rw [sub_lt_self_iff]
        exact inv_pos.mpr (by positivity)
      exact not_le_of_gt hu_lt_m hm_le_u

/-- Positive non-Dedekind-complete real-closed example on `algebraicClosure ℚ ℝ`: it is a
Euclidean field satisfying odd-degree polynomial root existence with algebraically closed
complexification, admits a nonempty bounded-above subset with no least upper bound in
`PaperLib.Field.IsEuclideanField.linearOrder`, and is not isomorphic as a ring to `ℝ`. -/
theorem algebraicClosure_rat_real_euclidean :
    let K := algebraicClosure ℚ ℝ
    IsEuclideanField K ∧
      (∀ f : K[X], Odd f.natDegree → ∃ x : K, f.IsRoot x) ∧
      IsAlgClosed (_root_.QuadraticAlgebra K (-1) 0) ∧
      (let : IsEuclideanField (algebraicClosure ℚ ℝ) := of_isRealClosed
       let o := linearOrder (algebraicClosure ℚ ℝ)
       let : LE (algebraicClosure ℚ ℝ) := o.toLE
       ∃ S : Set K, S.Nonempty ∧ BddAbove S ∧ ¬ ∃ m : K, IsLUB S m) ∧
      IsEmpty (K ≃+* ℝ) := by
  dsimp only
  have : IsRealClosed (algebraicClosure ℚ ℝ) := inferInstance
  let K := algebraicClosure ℚ ℝ
  have : IsEuclideanField (algebraicClosure ℚ ℝ) := of_isRealClosed
  have hodd : ∀ f : K[X], Odd f.natDegree → ∃ x : K, f.IsRoot x :=
    fun _ hf ↦ IsRealClosed.exists_isRoot_of_odd_natDegree hf
  have halg : IsAlgClosed (_root_.QuadraticAlgebra K (-1) 0) :=
    isAlgClosed_quadraticAlgebra_of_odd_roots hodd
  have hcard : #K ≤ ℵ₀ :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ K).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  have hempty : IsEmpty (K ≃+* ℝ) := ⟨fun e ↦ by
    have hlt : ℵ₀ < #ℝ := Cardinal.aleph0_lt_mk_iff.mpr inferInstance
    have hle : #ℝ ≤ #K := Cardinal.mk_le_of_injective e.symm.injective
    exact not_le_of_gt hlt (hle.trans hcard)⟩
  have hnot_surj :
      ¬ Set.SurjOn (algebraicClosure ℚ ℝ).val.toRingHom Set.univ Set.univ := fun h ↦ by
    have hcardR : #ℝ ≤ #K :=
      Cardinal.mk_le_of_surjective fun r ↦ let ⟨x, _, hx⟩ := h (Set.mem_univ r); ⟨x, hx⟩
    exact not_le_of_gt (Cardinal.aleph0_lt_mk_iff.mpr inferInstance) (hcardR.trans hcard)
  have hnot_complete :
      let : IsEuclideanField (algebraicClosure ℚ ℝ) := of_isRealClosed
      let o := linearOrder (algebraicClosure ℚ ℝ)
      let : LE (algebraicClosure ℚ ℝ) := o.toLE
      ∃ S : Set K, S.Nonempty ∧ BddAbove S ∧ ¬ ∃ m : K, IsLUB S m := by
    let : IsEuclideanField (algebraicClosure ℚ ℝ) := of_isRealClosed
    let := linearOrder (algebraicClosure ℚ ℝ)
    have := isStrictOrderedRing (algebraicClosure ℚ ℝ)
    exact exists_nonempty_bddAbove_not_isLUB_of_not_surj_real
      (algebraicClosure ℚ ℝ).val.toRingHom hnot_surj
  exact ⟨this, hodd, halg, hnot_complete, hempty⟩

private lemma not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) := by
  intro hsq
  have hnat : IsSquare (2 : ℕ) := (Rat.isSquare_natCast_iff (n := 2)).mp (by simpa using hsq)
  obtain ⟨k, hk⟩ := hnat
  rcases le_or_gt k 1 with hk1 | hk2
  · interval_cases k <;> omega
  · nlinarith

/-- Separating example on `ℚ`: `ℚ` is formally real and admits a unique set-theoretic ordering
(equivalently, a unique ring ordering), yet `ℚ` is neither Pythagorean nor Euclidean. -/
theorem rat_formallyReal_unique_ordering_and_not_euclidean :
    IsFormallyReal ℚ ∧
      (∃! S : Set ℚ, IsSetOrdering S) ∧
      ¬ IsPythagorean ℚ ∧
      ¬ IsEuclideanField ℚ := by
  have mem_ordering_of_nonneg :
      ∀ {P : _root_.Subsemiring ℚ}, P.IsOrdering → ∀ {q : ℚ}, 0 ≤ q → q ∈ P := by
    intro P hP q hq
    have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr hq
    let k : ℕ := q.num.toNat
    have hk : (k : ℚ) = q.num := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq_eq : q = ((k * q.den : ℕ) : ℚ) * ((q.den : ℚ)⁻¹) ^ 2 := by
      calc q = q.num / q.den := (Rat.num_div_den q).symm
        _ = (k : ℚ) / q.den := by rw [hk]
        _ = ((k * q.den : ℕ) : ℚ) * ((q.den : ℚ)⁻¹) ^ 2 := by
          push_cast
          field_simp [hden_ne]
    rw [hq_eq]
    exact P.mul_mem (natCast_mem P _) (hP.isPreordering.pow_two_mem _)
  have hnonneg_pre : (_root_.Subsemiring.nonneg ℚ).IsPreordering :=
    { mem_of_isSquare := fun hx ↦ hx.nonneg
      neg_one_notMem := by norm_num }
  have hnonneg_ord : (_root_.Subsemiring.nonneg ℚ).IsOrdering :=
    hnonneg_pre.isOrdering_of_isSpanning
      (_root_.Subsemiring.isSpanning_def.mpr fun q ↦ (le_total 0 q).imp id neg_nonneg.mpr)
  have huniqP : ∀ P : _root_.Subsemiring ℚ, P.IsOrdering → P = _root_.Subsemiring.nonneg ℚ := by
    intro P hP
    ext q
    rw [_root_.Subsemiring.mem_nonneg]
    refine ⟨fun hqP ↦ ?_, fun hq0 ↦ mem_ordering_of_nonneg hP hq0⟩
    by_contra hlt
    have hneg_pos : 0 ≤ -q := neg_nonneg.mpr (not_le.mp hlt).le
    have hnegP : -q ∈ P := mem_ordering_of_nonneg hP hneg_pos
    have hq0 : q = 0 := hP.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem hqP hnegP
    exact hlt (hq0 ▸ le_rfl)
  have huniqS : ∃! S : Set ℚ, IsSetOrdering S := by
    refine ⟨(_root_.Subsemiring.nonneg ℚ : Set ℚ),
      Subsemiring.IsOrdering.isSetOrdering hnonneg_ord, fun S hS ↦ ?_⟩
    simpa only [IsSetOrdering.coe_toSubsemiring] using
      congrArg (fun Q : _root_.Subsemiring ℚ ↦ (Q : Set ℚ))
        (huniqP hS.toSubsemiring hS.isOrdering_toSubsemiring)
  have hnot_pyth : ¬ IsPythagorean ℚ := fun h ↦ by
    have hsq2 : IsSquare ((1 : ℚ) ^ 2 + (1 : ℚ) ^ 2) := h.add_sq_isSquare 1 1
    exact not_isSquare_two_rat (by simpa only [one_pow, one_add_one_eq_two] using hsq2)
  have hnot_eucl : ¬ IsEuclideanField ℚ := fun h ↦
    hnot_pyth (@IsEuclideanField.isPythagorean ℚ _ h)
  exact ⟨inferInstance, huniqS, hnot_pyth, hnot_eucl⟩

/-- Separating example on `ℚ(√2) = QuadraticAlgebra ℚ 2 0`: it is formally real, yet admits
at least two distinct set-theoretic orderings and is therefore not Euclidean. -/
theorem quadSqrtTwo_formallyReal_two_orderings_and_not_euclidean :
    let : Fact (¬ IsSquare (2 : ℚ)) := ⟨fun h ↦ by
      have hnat : IsSquare (2 : ℕ) := (Rat.isSquare_natCast_iff (n := 2)).mp (by simpa using h)
      obtain ⟨k, hk⟩ := hnat
      rcases le_or_gt k 1 with hk1 | hk2
      · interval_cases k <;> omega
      · nlinarith⟩
    IsFormallyReal (_root_.QuadraticAlgebra ℚ 2 0) ∧
      (∃ S₁ S₂ : Set (_root_.QuadraticAlgebra ℚ 2 0),
        IsSetOrdering S₁ ∧ IsSetOrdering S₂ ∧ S₁ ≠ S₂) ∧
      ¬ IsEuclideanField (_root_.QuadraticAlgebra ℚ 2 0) := by
  let : Fact (¬ IsSquare (2 : ℚ)) := ⟨not_isSquare_two_rat⟩
  let φ₁ : _root_.QuadraticAlgebra ℚ 2 0 →ₐ[ℚ] ℝ :=
    _root_.QuadraticAlgebra.lift
      ⟨Real.sqrt 2, by simp [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]⟩
  let φ₂ : _root_.QuadraticAlgebra ℚ 2 0 →ₐ[ℚ] ℝ :=
    _root_.QuadraticAlgebra.lift
      ⟨-Real.sqrt 2, by simp [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]⟩
  have hordR : (_root_.Subsemiring.sumSq ℝ).IsOrdering := IsRealClosed.isOrdering_sumSq
  let P₁ : _root_.Subsemiring (_root_.QuadraticAlgebra ℚ 2 0) :=
    (_root_.Subsemiring.sumSq ℝ).comap φ₁.toRingHom
  let P₂ : _root_.Subsemiring (_root_.QuadraticAlgebra ℚ 2 0) :=
    (_root_.Subsemiring.sumSq ℝ).comap φ₂.toRingHom
  have hP₁ : P₁.IsOrdering := hordR.comap φ₁.toRingHom
  have hP₂ : P₂.IsOrdering := hordR.comap φ₂.toRingHom
  have hfr : IsFormallyReal (_root_.QuadraticAlgebra ℚ 2 0) :=
    isFormallyReal_iff_nonempty_isOrdering.mpr ⟨⟨P₁, hP₁⟩⟩
  have hω₁ : (_root_.QuadraticAlgebra.omega : _root_.QuadraticAlgebra ℚ 2 0) ∈ (P₁ : Set _) := by
    change φ₁ _root_.QuadraticAlgebra.omega ∈ _root_.Subsemiring.sumSq ℝ
    have hval : φ₁ _root_.QuadraticAlgebra.omega = Real.sqrt 2 := by
      simp [φ₁]
    rw [hval, IsRealClosed.mem_sumSq_iff_isSquare]
    exact IsSquare.of_nonneg (Real.sqrt_nonneg 2)
  have hω₂ : (_root_.QuadraticAlgebra.omega : _root_.QuadraticAlgebra ℚ 2 0) ∉ (P₂ : Set _) := by
    intro hmem
    have hmem' : φ₂ _root_.QuadraticAlgebra.omega ∈ _root_.Subsemiring.sumSq ℝ := hmem
    have hval : φ₂ _root_.QuadraticAlgebra.omega = -Real.sqrt 2 := by
      simp [φ₂]
    rw [hval, IsRealClosed.mem_sumSq_iff_isSquare] at hmem'
    have hnn : 0 ≤ -Real.sqrt 2 := hmem'.nonneg
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hne :
      (P₁ : Set (_root_.QuadraticAlgebra ℚ 2 0)) ≠ (P₂ : Set (_root_.QuadraticAlgebra ℚ 2 0)) :=
    fun heq ↦ hω₂ (heq ▸ hω₁)
  have hnot_eucl : ¬ IsEuclideanField (_root_.QuadraticAlgebra ℚ 2 0) := fun h ↦ by
    have : Unique {S : Set (_root_.QuadraticAlgebra ℚ 2 0) // IsSetOrdering S} :=
      @instUniqueSubtypeIsSetOrdering (_root_.QuadraticAlgebra ℚ 2 0) _ h
    have hsub : (⟨(P₁ : Set _), Subsemiring.IsOrdering.isSetOrdering hP₁⟩ :
        {S : Set (_root_.QuadraticAlgebra ℚ 2 0) // IsSetOrdering S}) =
        ⟨(P₂ : Set _), Subsemiring.IsOrdering.isSetOrdering hP₂⟩ := Subsingleton.elim _ _
    exact hne (congrArg Subtype.val hsub)
  exact ⟨hfr, ⟨(P₁ : Set _), (P₂ : Set _), Subsemiring.IsOrdering.isSetOrdering hP₁,
    Subsemiring.IsOrdering.isSetOrdering hP₂, hne⟩, hnot_eucl⟩

/-- Separating example on `ℂ`: `ℂ` is quadratically closed and every odd-degree polynomial over
`ℂ` has a root, yet `ℂ` is neither formally real nor Euclidean since `-1 = Complex.I ^ 2`. -/
theorem complex_quadClosed_oddRoots_and_not_euclidean :
    IsQuadraticallyClosed ℂ ∧
      (∀ f : ℂ[X], Odd f.natDegree → ∃ z : ℂ, f.IsRoot z) ∧
      ¬ IsFormallyReal ℂ ∧
      ¬ IsEuclideanField ℂ := by
  have : IsAlgClosed ℂ := real_isEuclideanField_and_algClosed.2.2.2
  refine ⟨inferInstance, fun f hf ↦ ?_, IsQuadraticallyClosed.not_isFormallyReal,
    fun h ↦ IsQuadraticallyClosed.not_isFormallyReal h.toIsFormallyReal⟩
  exact IsAlgClosed.exists_root f (natDegree_pos_iff_degree_pos.mp hf.pos).ne'

end Field.IsEuclideanField

end Witnesses

end PaperLib

end
