module

public import TauCeti.KnotTheory.SeifertMatrix.Polynomial.Conway
public import TauCeti.KnotTheory.SeifertMatrix.SEquivalence
public import TauCeti.KnotTheory.TristramLevine.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.KnotTheory.SeifertMatrix.Alexander
import TauCeti.KnotTheory.SeifertMatrix.Conway
import TauCeti.KnotTheory.Signature
import TauCeti.KnotTheory.TristramLevine.Enlargement
import TauCeti.KnotTheory.TristramLevine.SEquivalence
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew
import TauCeti.LinearAlgebra.Matrix.Signature

/-!
# Seifert Matrix S-Equivalence, Alexander–Conway Symmetry, and Genus Bounds

This module develops a paper-independent API for Seifert matrix invariants of knots within
`KnotTheory.BraidSeifertHomfly`, extending the canonical invariants `TauCeti.KnotTheory.alexander`,
`Matrix.conwayPolynomial`, `Matrix.signature`, and `TauCeti.KnotTheory.tristramLevineSignature`,
all proved under standard Lean axioms.

## Main definitions

* `KnotTheory.BraidSeifertHomfly.seifertAlexanderPoly`: the normalized symmetric Alexander
  Laurent polynomial $\Delta_V(t) = t^{-\lfloor n/2 \rfloor} \det(t V - V^{\mathsf{T}})$.
* `KnotTheory.BraidSeifertHomfly.seifertKnotDet`: the knot determinant
  $|\Delta_V(-1)| = |\det(V + V^{\mathsf{T}})|$.
* `KnotTheory.BraidSeifertHomfly.IsIntegralKnotSeifert`: the knot Seifert matrix condition
  $\det(V - V^{\mathsf{T}}) = 1$.
* `KnotTheory.BraidSeifertHomfly.laurentSpan`: the degree span $\max(\mathrm{supp}\, p) -
  \min(\mathrm{supp}\, p)$ of a Laurent polynomial.

## Main theorems

* `KnotTheory.BraidSeifertHomfly.seifertMatrix_sEquivalence_invariance`: simultaneous
  invariance of `seifertAlexanderPoly`, `Matrix.conwayPolynomial`, `seifertKnotDet`,
  `Matrix.signature`, `TauCeti.KnotTheory.tristramLevineSignature`, and `IsIntegralKnotSeifert`
  under $S$-equivalence, together with elementary congruence, `Fin`-enlargement, and mirror
  theorems.
* `KnotTheory.BraidSeifertHomfly.alexanderPoly_palindromic_evalOne_eq_one`: palindromic symmetry
  $\Delta_V(t^{-1}) = \Delta_V(t)$ and normalization $\Delta_V(1) = 1$, plus the odd positive
  determinant corollary `alexanderPoly_evalNegOne_odd_knotDet`.
* Connected-sum block-diagonal multiplicativity of `seifertAlexanderPoly`,
  `Matrix.conwayPolynomial`, `seifertKnotDet`, and additivity of real and Tristram–Levine
  signatures.
* `KnotTheory.BraidSeifertHomfly.laurentSpan_seifertAlexanderPoly_le`,
  `KnotTheory.BraidSeifertHomfly.seifertGenus_lower_bound`, and
  `KnotTheory.BraidSeifertHomfly.natDegree_conwayPolynomial_le`: Seifert genus lower bounds
  proved directly from the Leibniz expansion of the determinant.
* Explicit computations and sharpness witnesses for the unknot, trefoil, figure-eight knot,
  their connected sum, and non-equivalence separations.
-/

public section

namespace KnotTheory.BraidSeifertHomfly

open Matrix LaurentPolynomial
open scoped Polynomial

section CoreDefs

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The normalized symmetric Alexander Laurent polynomial of a Seifert matrix `V`. -/
noncomputable def seifertAlexanderPoly (V : Matrix ι ι R) : R[T;T⁻¹] :=
  TauCeti.KnotTheory.alexander V

/-- Defining equation for `seifertAlexanderPoly`. -/
theorem seifertAlexanderPoly_def (V : Matrix ι ι R) :
    seifertAlexanderPoly V = TauCeti.KnotTheory.alexander V := by
  rfl

/-- Constant coefficient of `Matrix.conwayPolynomial V` equals `det (V - Vᵀ)`. -/
theorem coeff_zero_conwayPolynomial (V : Matrix ι ι R) :
    V.conwayPolynomial.coeff 0 = (V - Vᵀ).det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.eval₂_id]
  simpa using Matrix.eval₂_conwayPolynomial V (RingHom.id R) (1 : Rˣ)

/-- Evaluation of `Matrix.conwayPolynomial V` at `0` equals `det (V - Vᵀ)`. -/
theorem eval_zero_conwayPolynomial (V : Matrix ι ι R) :
    V.conwayPolynomial.eval 0 = (V - Vᵀ).det := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_conwayPolynomial]

/-- The knot determinant `|Δ_V(-1)| = |det (V + Vᵀ)|` of an integral Seifert matrix `V`. -/
def seifertKnotDet (V : Matrix ι ι ℤ) : ℕ :=
  (V + Vᵀ).det.natAbs

/-- Defining equation for `seifertKnotDet`. -/
theorem seifertKnotDet_def (V : Matrix ι ι ℤ) :
    seifertKnotDet V = (V + Vᵀ).det.natAbs := by
  rfl

/-- `seifertKnotDet` in terms of `seifertAlexanderPoly` evaluated at `-1`. -/
theorem seifertKnotDet_eq_eval₂_neg_one (V : Matrix ι ι ℤ) :
    seifertKnotDet V =
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (seifertAlexanderPoly V)).natAbs := by
  have hev := TauCeti.KnotTheory.eval₂_alexander (RingHom.id ℤ) (-1 : ℤˣ) V
  have hmat : ((-1 : ℤˣ) : ℤ) • V.map (RingHom.id ℤ) - (V.map (RingHom.id ℤ))ᵀ = -(V + Vᵀ) := by
    ext i j; simp; ring
  have hnat : ((((-1 : ℤˣ) ^ (-((Fintype.card ι / 2 : ℕ) : ℤ)) : ℤˣ).val *
      (-1 : ℤ) ^ Fintype.card ι)).natAbs = 1 := by
    have hu : IsUnit (((-1 : ℤˣ) ^ (-((Fintype.card ι / 2 : ℕ) : ℤ)) : ℤˣ).val *
        (-1 : ℤ) ^ Fintype.card ι) := (Units.isUnit _).mul (IsUnit.pow _ isUnit_one.neg)
    rcases Int.isUnit_eq_one_or hu with h | h <;> (rw [h]; decide)
  rw [seifertAlexanderPoly_def, hev, hmat, Matrix.det_neg, ← mul_assoc, Int.natAbs_mul, hnat,
    one_mul, seifertKnotDet_def]

/-- Reindexing an integral Seifert matrix preserves `seifertKnotDet`. -/
theorem seifertKnotDet_submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι ℤ) (e : κ ≃ ι) :
    seifertKnotDet (V.submatrix e e) = seifertKnotDet V := by
  rw [seifertKnotDet_eq_eval₂_neg_one, seifertKnotDet_eq_eval₂_neg_one,
    seifertAlexanderPoly_def, seifertAlexanderPoly_def, Matrix.alexander_submatrix_equiv_self]

/-- `seifertKnotDet` of an empty integral Seifert matrix is `1`. -/
@[simp]
theorem seifertKnotDet_of_isEmpty [IsEmpty ι] (V : Matrix ι ι ℤ) : seifertKnotDet V = 1 := by
  rw [seifertKnotDet_eq_eval₂_neg_one, seifertAlexanderPoly_def,
    TauCeti.KnotTheory.alexander_of_isEmpty]
  simp

/-- Predicate asserting that `V` satisfies the knot Seifert matrix condition
`det (V - Vᵀ) = 1`. -/
def IsIntegralKnotSeifert (V : Matrix ι ι R) : Prop := (V - Vᵀ).det = 1

/-- Unapplied defining equation for `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_def (V : Matrix ι ι R) :
    IsIntegralKnotSeifert V = ((V - Vᵀ).det = 1) := by rfl

/-- Characterization of `IsIntegralKnotSeifert` via `det (V - Vᵀ) = 1`. -/
@[simp]
theorem isIntegralKnotSeifert_iff (V : Matrix ι ι R) :
    IsIntegralKnotSeifert V ↔ (V - Vᵀ).det = 1 := by rfl

private theorem det_alternating_eq_zero_of_odd
    (A : Matrix ι ι R) (hT : ∀ i j, A j i = -A i j) (hd : ∀ i, A i i = 0)
    (hodd : Odd (Fintype.card ι)) : A.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_involution (fun σ _ ↦ σ⁻¹) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _)
    (fun σ _ ↦ inv_inv σ)
  · intro σ _
    have hprod : (∏ i : ι, A (σ⁻¹ i) i) = -(∏ i : ι, A (σ i) i) := by
      calc (∏ i : ι, A (σ⁻¹ i) i)
          = ∏ i : ι, A i (σ i) :=
              (Fintype.prod_equiv σ (fun i ↦ A i (σ i)) (fun i ↦ A (σ⁻¹ i) i)
                (fun i ↦ by simp)).symm
        _ = ∏ i : ι, -A (σ i) i := Finset.prod_congr rfl (fun i _ ↦ hT (σ i) i)
        _ = (-1 : R) ^ Fintype.card ι * ∏ i : ι, A (σ i) i := by
          rw [Finset.prod_neg, Finset.card_univ]
        _ = -(∏ i : ι, A (σ i) i) := by rw [hodd.neg_one_pow, neg_one_mul]
    rw [Equiv.Perm.sign_inv, hprod, smul_neg, add_neg_cancel]
  · intro σ _ hne hinv; apply hne
    have hfix : ∃ i : ι, σ i = i := by
      by_contra hno; push Not at hno
      have hsum : (∑ _i : ι, (1 : ZMod 2)) = 0 :=
        Finset.sum_involution (fun i _ ↦ σ i) (fun _ _ ↦ by decide)
          (fun i _ _ ↦ hno i) (fun _ _ ↦ Finset.mem_univ _) fun i _ ↦
            (congrArg (fun τ : Equiv.Perm ι ↦ τ (σ i)) hinv).symm.trans (σ.symm_apply_apply i)
      rw [Finset.sum_const, Finset.card_univ, nsmul_one] at hsum
      obtain ⟨k, hk⟩ := hodd; have h2 : (2 : ZMod 2) = 0 := rfl
      have h1 : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by simp [Nat.cast_add, Nat.cast_mul, h2]
      rw [hk, h1] at hsum; exact one_ne_zero hsum
    obtain ⟨i, hi⟩ := hfix
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hd]), smul_zero]

/-- `IsIntegralKnotSeifert` holds iff `Δ_V(1) = 1`. -/
theorem isIntegralKnotSeifert_iff_eval₂_one (V : Matrix ι ι R) :
    IsIntegralKnotSeifert V ↔
      LaurentPolynomial.eval₂ (RingHom.id R) 1 (seifertAlexanderPoly V) = 1 := by
  rw [isIntegralKnotSeifert_iff, seifertAlexanderPoly_def, TauCeti.KnotTheory.eval₂_one_alexander]

/-- Over a nontrivial commutative ring, every knot Seifert matrix has even size. -/
theorem IsIntegralKnotSeifert.even_card [Nontrivial R] {V : Matrix ι ι R}
    (hV : IsIntegralKnotSeifert V) : Even (Fintype.card ι) := by
  rcases Nat.even_or_odd (Fintype.card ι) with heven | hodd
  · exact heven
  · have h0 : (V - Vᵀ).det = 0 :=
      det_alternating_eq_zero_of_odd (V - Vᵀ) (fun i j ↦ by simp) (fun i ↦ by simp) hodd
    exact False.elim (one_ne_zero (((isIntegralKnotSeifert_iff V).mp hV).symm.trans h0))

/-- Over a nontrivial commutative ring, every knot Seifert matrix has size `2 * g` for some `g`. -/
theorem IsIntegralKnotSeifert.exists_card_eq_two_mul [Nontrivial R] {V : Matrix ι ι R}
    (hV : IsIntegralKnotSeifert V) : ∃ g : ℕ, Fintype.card ι = 2 * g := by
  obtain ⟨g, hg⟩ := hV.even_card; exact ⟨g, by omega⟩

/-- Over `ℤ`, `det (V - Vᵀ) = 1` is equivalent to `IsUnit (V - Vᵀ).det` because alternating
matrices have nonnegative determinant. -/
theorem isIntegralKnotSeifert_int_iff_isUnit (V : Matrix ι ι ℤ) :
    IsIntegralKnotSeifert V ↔ IsUnit (V - Vᵀ).det := by
  refine ⟨fun hV ↦ (isIntegralKnotSeifert_iff V).mp hV ▸ isUnit_one, fun hu ↦ ?_⟩
  obtain ⟨k, hk⟩ := Matrix.isSquare_det_of_transpose_eq_neg (M := V - Vᵀ) (by ext i j; simp)
  have hnonneg : 0 ≤ (V - Vᵀ).det := hk ▸ mul_self_nonneg k
  rcases Int.isUnit_eq_one_or hu with h1 | hm1
  · exact (isIntegralKnotSeifert_iff V).mpr h1
  · omega

/-- An empty matrix trivially satisfies `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_of_isEmpty [IsEmpty ι] (V : Matrix ι ι R) :
    IsIntegralKnotSeifert V := by
  rw [isIntegralKnotSeifert_iff, Matrix.det_isEmpty]

/-- Reindexing preserves `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_submatrix_equiv_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (V : Matrix ι ι R) :
    IsIntegralKnotSeifert (V.submatrix e e) ↔ IsIntegralKnotSeifert V := by
  rw [isIntegralKnotSeifert_iff_eval₂_one, isIntegralKnotSeifert_iff_eval₂_one,
    seifertAlexanderPoly_def, seifertAlexanderPoly_def, Matrix.alexander_submatrix_equiv_self]

end CoreDefs

section SEquivalenceInvariance

open TauCeti.KnotTheory

private lemma map_intCast_mul_mul_transpose {ι : Type*} [Fintype ι]
    (P V : Matrix ι ι ℤ) :
    (P * V * Pᵀ).map ((↑) : ℤ → ℝ) =
      P.map ((↑) : ℤ → ℝ) * V.map ((↑) : ℤ → ℝ) * (P.map ((↑) : ℤ → ℝ))ᵀ := by
  change (P * V * Pᵀ).map (Int.castRingHom ℝ) =
    P.map (Int.castRingHom ℝ) * V.map (Int.castRingHom ℝ) * (P.map (Int.castRingHom ℝ))ᵀ
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]

private lemma isUnit_det_map_intCast_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℤ} (hP : IsUnit P.det) :
    IsUnit (P.map ((↑) : ℤ → ℝ)).det := by
  have hdet : (P.map ((↑) : ℤ → ℝ)).det = ((P.det : ℤ) : ℝ) := by
    simpa using ((Int.castRingHom ℝ).map_det P).symm
  rw [hdet]
  exact hP.map (Int.castRingHom ℝ)

private lemma det_sq_eq_one_of_isUnit_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℤ} (hP : IsUnit P.det) : P.det ^ 2 = 1 := by
  rcases Int.isUnit_iff.mp hP with h | h <;> simp [h]

/-- Unified `S`-equivalence invariance theorem for Alexander polynomial, Conway polynomial,
knot determinant, Murasugi signature, Tristram–Levine signatures, and the knot Seifert matrix
condition. -/
theorem seifertMatrix_sEquivalence_invariance {V W : IntegralSquareMatrix}
    (h : V.SEquivalent W) :
    seifertAlexanderPoly V.2 = seifertAlexanderPoly W.2 ∧
    V.2.conwayPolynomial = W.2.conwayPolynomial ∧
    seifertKnotDet V.2 = seifertKnotDet W.2 ∧
    Matrix.signature (V.2.map ((↑) : ℤ → ℝ)) = Matrix.signature (W.2.map ((↑) : ℤ → ℝ)) ∧
    (∀ ω : ℂ,
      tristramLevineSignature (V.2.map ((↑) : ℤ → ℝ)) ω =
        tristramLevineSignature (W.2.map ((↑) : ℤ → ℝ)) ω) ∧
    (IsIntegralKnotSeifert V.2 ↔ IsIntegralKnotSeifert W.2) := by
  have hdet : seifertKnotDet V.2 = seifertKnotDet W.2 := by
    rw [seifertKnotDet_eq_eval₂_neg_one, seifertKnotDet_eq_eval₂_neg_one,
      seifertAlexanderPoly_def, seifertAlexanderPoly_def, h.alexander_eq]
  have htl : ∀ ω : ℂ,
      tristramLevineSignature (V.2.map ((↑) : ℤ → ℝ)) ω =
        tristramLevineSignature (W.2.map ((↑) : ℤ → ℝ)) ω :=
    fun ω ↦ h.tristramLevineSignature_eq ω
  refine ⟨h.alexander_eq, h.conwayPolynomial_eq, hdet, ?_, htl, ?_⟩
  · rw [← tristramLevineSignature_neg_one (V.2.map ((↑) : ℤ → ℝ)),
      ← tristramLevineSignature_neg_one (W.2.map ((↑) : ℤ → ℝ))]
    exact htl (-1)
  · rw [isIntegralKnotSeifert_iff_eval₂_one, isIntegralKnotSeifert_iff_eval₂_one,
      seifertAlexanderPoly_def, seifertAlexanderPoly_def, h.alexander_eq]

/-- `S`-equivalent integral Seifert matrices have equal knot determinants. -/
theorem seifertKnotDet_eq_of_sEquivalent {V W : IntegralSquareMatrix}
    (h : V.SEquivalent W) : seifertKnotDet V.2 = seifertKnotDet W.2 :=
  (seifertMatrix_sEquivalence_invariance h).2.2.1

/-- `S`-equivalent integral Seifert matrices have equal Murasugi signatures. -/
theorem signature_intCast_eq_of_sEquivalent {V W : IntegralSquareMatrix}
    (h : V.SEquivalent W) :
    Matrix.signature (V.2.map ((↑) : ℤ → ℝ)) = Matrix.signature (W.2.map ((↑) : ℤ → ℝ)) :=
  (seifertMatrix_sEquivalence_invariance h).2.2.2.1

/-- `S`-equivalence preserves the knot Seifert matrix condition. -/
theorem isIntegralKnotSeifert_iff_of_sEquivalent {V W : IntegralSquareMatrix}
    (h : V.SEquivalent W) : IsIntegralKnotSeifert V.2 ↔ IsIntegralKnotSeifert W.2 :=
  (seifertMatrix_sEquivalence_invariance h).2.2.2.2.2

/-! ### Elementary Move Invariance: Unimodular Congruence -/

section Congruence

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Unimodular congruence over `ℤ` preserves `seifertAlexanderPoly`. -/
theorem seifertAlexanderPoly_congr {P : Matrix ι ι ℤ} (hP : IsUnit P.det)
    (V : Matrix ι ι ℤ) : seifertAlexanderPoly (P * V * Pᵀ) = seifertAlexanderPoly V :=
  alexander_congruence_of_det_sq_eq_one V (det_sq_eq_one_of_isUnit_int hP)

/-- Unimodular congruence over `ℤ` preserves `Matrix.conwayPolynomial`. -/
theorem conwayPolynomial_congr {P : Matrix ι ι ℤ} (hP : IsUnit P.det)
    (V : Matrix ι ι ℤ) : (P * V * Pᵀ).conwayPolynomial = V.conwayPolynomial :=
  Matrix.conwayPolynomial_congruence_of_det_sq_eq_one V (det_sq_eq_one_of_isUnit_int hP)

/-- Unimodular congruence preserves `seifertKnotDet`. -/
theorem seifertKnotDet_congr {P : Matrix ι ι ℤ} (hP : IsUnit P.det) (V : Matrix ι ι ℤ) :
    seifertKnotDet (P * V * Pᵀ) = seifertKnotDet V := by
  simp only [seifertKnotDet_eq_eval₂_neg_one, seifertAlexanderPoly_congr hP V]

/-- Unimodular congruence over `ℤ` preserves `Matrix.signature` of the real cast. -/
theorem signature_intCast_congr {P : Matrix ι ι ℤ} (hP : IsUnit P.det) (V : Matrix ι ι ℤ) :
    Matrix.signature ((P * V * Pᵀ).map ((↑) : ℤ → ℝ)) =
      Matrix.signature (V.map ((↑) : ℤ → ℝ)) := by
  rw [map_intCast_mul_mul_transpose]
  exact Matrix.signature_congr (isUnit_det_map_intCast_real hP) (V.map ((↑) : ℤ → ℝ))

/-- Unimodular congruence over `ℤ` preserves `tristramLevineSignature` of the real cast. -/
theorem tristramLevineSignature_intCast_congr {P : Matrix ι ι ℤ} (hP : IsUnit P.det)
    (V : Matrix ι ι ℤ) (ω : ℂ) :
    tristramLevineSignature ((P * V * Pᵀ).map ((↑) : ℤ → ℝ)) ω =
      tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ω := by
  rw [map_intCast_mul_mul_transpose]
  exact tristramLevineSignature_congr (isUnit_det_map_intCast_real hP) (V.map ((↑) : ℤ → ℝ)) ω

/-- Congruence by a matrix with `P.det ^ 2 = 1` preserves `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_congr_iff_of_det_sq_eq_one {P : Matrix ι ι R}
    (hP : P.det ^ 2 = 1) (V : Matrix ι ι R) :
    IsIntegralKnotSeifert (P * V * Pᵀ) ↔ IsIntegralKnotSeifert V := by
  simp only [isIntegralKnotSeifert_iff_eval₂_one, seifertAlexanderPoly_def,
    alexander_congruence_of_det_sq_eq_one V hP]

/-- Unimodular congruence over `ℤ` preserves `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_congr_iff {P : Matrix ι ι ℤ} (hP : IsUnit P.det)
    (V : Matrix ι ι ℤ) : IsIntegralKnotSeifert (P * V * Pᵀ) ↔ IsIntegralKnotSeifert V :=
  isIntegralKnotSeifert_congr_iff_of_det_sq_eq_one (det_sq_eq_one_of_isUnit_int hP) V

end Congruence

/-! ### Elementary Move Invariance: Column and Row Enlargements -/

section Enlargement

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- `Fin`-indexed column enlargement preserves `seifertAlexanderPoly`. -/
theorem seifertAlexanderPoly_enlargeColumnFin {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (ξ : Fin n → R) : seifertAlexanderPoly (enlargeColumnFin V ξ) = seifertAlexanderPoly V := by
  rw [seifertAlexanderPoly_def, seifertAlexanderPoly_def, enlargeColumnFin_def,
    Matrix.alexander_submatrix_equiv_self, alexander_enlargeColumn]

/-- `Fin`-indexed row enlargement preserves `seifertAlexanderPoly`. -/
theorem seifertAlexanderPoly_enlargeRowFin {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (η : Fin n → R) : seifertAlexanderPoly (enlargeRowFin V η) = seifertAlexanderPoly V := by
  rw [seifertAlexanderPoly_def, seifertAlexanderPoly_def, enlargeRowFin_def,
    Matrix.alexander_submatrix_equiv_self, alexander_enlargeRow]

/-- Column enlargement preserves `Matrix.conwayPolynomial`. -/
theorem conwayPolynomial_enlargeColumn (V : Matrix ι ι R) (ξ : ι → R) :
    (enlargeColumn V ξ).conwayPolynomial = V.conwayPolynomial :=
  Matrix.conwayPolynomial_eq_of_alexander_eq _ _ (by simp) (alexander_enlargeColumn V ξ)

/-- `Fin`-indexed column enlargement preserves `Matrix.conwayPolynomial`. -/
theorem conwayPolynomial_enlargeColumnFin {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (ξ : Fin n → R) : (enlargeColumnFin V ξ).conwayPolynomial = V.conwayPolynomial := by
  rw [enlargeColumnFin_def, Matrix.conwayPolynomial_submatrix_equiv_self,
    conwayPolynomial_enlargeColumn]

/-- Row enlargement preserves `Matrix.conwayPolynomial`. -/
theorem conwayPolynomial_enlargeRow (V : Matrix ι ι R) (η : ι → R) :
    (enlargeRow V η).conwayPolynomial = V.conwayPolynomial :=
  Matrix.conwayPolynomial_eq_of_alexander_eq _ _ (by simp) (alexander_enlargeRow V η)

/-- `Fin`-indexed row enlargement preserves `Matrix.conwayPolynomial`. -/
theorem conwayPolynomial_enlargeRowFin {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (η : Fin n → R) : (enlargeRowFin V η).conwayPolynomial = V.conwayPolynomial := by
  rw [enlargeRowFin_def, Matrix.conwayPolynomial_submatrix_equiv_self,
    conwayPolynomial_enlargeRow]

/-- Column enlargement preserves `seifertKnotDet`. -/
theorem seifertKnotDet_enlargeColumn (V : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    seifertKnotDet (enlargeColumn V ξ) = seifertKnotDet V := by
  simp only [seifertKnotDet_eq_eval₂_neg_one, seifertAlexanderPoly_def, alexander_enlargeColumn]

/-- `Fin`-indexed column enlargement preserves `seifertKnotDet`. -/
theorem seifertKnotDet_enlargeColumnFin {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (ξ : Fin n → ℤ) : seifertKnotDet (enlargeColumnFin V ξ) = seifertKnotDet V := by
  simp only [seifertKnotDet_eq_eval₂_neg_one, seifertAlexanderPoly_enlargeColumnFin]

/-- Row enlargement preserves `seifertKnotDet`. -/
theorem seifertKnotDet_enlargeRow (V : Matrix ι ι ℤ) (η : ι → ℤ) :
    seifertKnotDet (enlargeRow V η) = seifertKnotDet V := by
  simp only [seifertKnotDet_eq_eval₂_neg_one, seifertAlexanderPoly_def, alexander_enlargeRow]

/-- `Fin`-indexed row enlargement preserves `seifertKnotDet`. -/
theorem seifertKnotDet_enlargeRowFin {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (η : Fin n → ℤ) : seifertKnotDet (enlargeRowFin V η) = seifertKnotDet V := by
  simp only [seifertKnotDet_eq_eval₂_neg_one, seifertAlexanderPoly_enlargeRowFin]

/-- `Fin`-indexed column enlargement preserves `Matrix.signature` of the real cast. -/
theorem signature_intCast_enlargeColumnFin {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (ξ : Fin n → ℤ) :
    Matrix.signature ((enlargeColumnFin V ξ).map ((↑) : ℤ → ℝ)) =
      Matrix.signature (V.map ((↑) : ℤ → ℝ)) := by
  rw [enlargeColumnFin_def, ← Matrix.submatrix_map,
    Matrix.signature_submatrix_equiv_self finSumFinEquiv,
    show (enlargeColumn V ξ).map ((↑) : ℤ → ℝ) =
      enlargeColumn (V.map ((↑) : ℤ → ℝ)) (((↑) : ℤ → ℝ) ∘ ξ) from
        map_enlargeColumn (Int.castRingHom ℝ) V ξ,
    signature_enlargeColumn]

/-- `Fin`-indexed row enlargement preserves `Matrix.signature` of the real cast. -/
theorem signature_intCast_enlargeRowFin {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (η : Fin n → ℤ) :
    Matrix.signature ((enlargeRowFin V η).map ((↑) : ℤ → ℝ)) =
      Matrix.signature (V.map ((↑) : ℤ → ℝ)) := by
  rw [enlargeRowFin_def, ← Matrix.submatrix_map,
    Matrix.signature_submatrix_equiv_self finSumFinEquiv,
    show (enlargeRow V η).map ((↑) : ℤ → ℝ) =
      enlargeRow (V.map ((↑) : ℤ → ℝ)) (((↑) : ℤ → ℝ) ∘ η) from
        map_enlargeRow (Int.castRingHom ℝ) V η,
    signature_enlargeRow]

omit [DecidableEq ι] in
/-- Reindexing an integral Seifert matrix preserves `tristramLevineSignature` of the real cast. -/
theorem tristramLevineSignature_intCast_submatrix_equiv {κ : Type*} [Fintype κ]
    (e : ι ≃ κ) (V : Matrix ι ι ℤ) (ω : ℂ) :
    tristramLevineSignature ((V.submatrix e.symm e.symm).map ((↑) : ℤ → ℝ)) ω =
      tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ω := by
  simpa only [Matrix.submatrix_map] using
    tristramLevineSignature_submatrix_equiv_self e (V.map ((↑) : ℤ → ℝ)) ω

/-- `Fin`-indexed column enlargement preserves `tristramLevineSignature` of the real cast. -/
theorem tristramLevineSignature_intCast_enlargeColumnFin {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (ξ : Fin n → ℤ) (ω : ℂ) :
    tristramLevineSignature ((enlargeColumnFin V ξ).map ((↑) : ℤ → ℝ)) ω =
      tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ω := by
  rw [enlargeColumnFin_def, ← Matrix.submatrix_map,
    tristramLevineSignature_submatrix_equiv_self finSumFinEquiv,
    show (enlargeColumn V ξ).map ((↑) : ℤ → ℝ) =
      enlargeColumn (V.map ((↑) : ℤ → ℝ)) (((↑) : ℤ → ℝ) ∘ ξ) from
        map_enlargeColumn (Int.castRingHom ℝ) V ξ,
    tristramLevineSignature_enlargeColumn]

/-- `Fin`-indexed row enlargement preserves `tristramLevineSignature` of the real cast. -/
theorem tristramLevineSignature_intCast_enlargeRowFin {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (η : Fin n → ℤ) (ω : ℂ) :
    tristramLevineSignature ((enlargeRowFin V η).map ((↑) : ℤ → ℝ)) ω =
      tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ω := by
  rw [enlargeRowFin_def, ← Matrix.submatrix_map,
    tristramLevineSignature_submatrix_equiv_self finSumFinEquiv,
    show (enlargeRow V η).map ((↑) : ℤ → ℝ) =
      enlargeRow (V.map ((↑) : ℤ → ℝ)) (((↑) : ℤ → ℝ) ∘ η) from
        map_enlargeRow (Int.castRingHom ℝ) V η,
    tristramLevineSignature_enlargeRow]

/-- Column enlargement preserves `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_enlargeColumn_iff (V : Matrix ι ι R) (ξ : ι → R) :
    IsIntegralKnotSeifert (enlargeColumn V ξ) ↔ IsIntegralKnotSeifert V := by
  simp only [isIntegralKnotSeifert_iff_eval₂_one, seifertAlexanderPoly_def, alexander_enlargeColumn]

/-- `Fin`-indexed column enlargement preserves `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_enlargeColumnFin_iff {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (ξ : Fin n → R) : IsIntegralKnotSeifert (enlargeColumnFin V ξ) ↔ IsIntegralKnotSeifert V := by
  simp only [isIntegralKnotSeifert_iff_eval₂_one, seifertAlexanderPoly_enlargeColumnFin]

/-- Row enlargement preserves `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_enlargeRow_iff (V : Matrix ι ι R) (η : ι → R) :
    IsIntegralKnotSeifert (enlargeRow V η) ↔ IsIntegralKnotSeifert V := by
  simp only [isIntegralKnotSeifert_iff_eval₂_one, seifertAlexanderPoly_def, alexander_enlargeRow]

/-- `Fin`-indexed row enlargement preserves `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_enlargeRowFin_iff {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (η : Fin n → R) : IsIntegralKnotSeifert (enlargeRowFin V η) ↔ IsIntegralKnotSeifert V := by
  simp only [isIntegralKnotSeifert_iff_eval₂_one, seifertAlexanderPoly_enlargeRowFin]

end Enlargement

/-! ### Transpose, Negation, and Mirror-Image Invariance -/

section TransposeMirror

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Taking the mirror Seifert matrix `-Vᵀ` preserves `seifertAlexanderPoly` on even sizes. -/
theorem seifertAlexanderPoly_neg_transpose (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    seifertAlexanderPoly (-Vᵀ) = seifertAlexanderPoly V := by
  rcases h with ⟨g, hg⟩
  rw [seifertAlexanderPoly_def, seifertAlexanderPoly_def,
    alexander_neg (g := g) Vᵀ (by omega), alexander_transpose]

/-- Negating an even-sized Seifert matrix preserves `Matrix.conwayPolynomial`. -/
theorem conwayPolynomial_neg (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    (-V).conwayPolynomial = V.conwayPolynomial := by
  refine ((Matrix.conwayPolynomial_eq_iff (-V) V.conwayPolynomial).mpr ?_).symm
  have hmat : (-V).seifertConwayMatrix = -V.seifertConwayMatrix := by
    ext i j; simp [Matrix.seifertConwayMatrix_apply]; ring
  rw [Matrix.eval₂_C_conwayPolynomial, Matrix.seifertConwayDeterminant_def,
    Matrix.seifertConwayDeterminant_def, hmat, Matrix.det_neg, h.neg_one_pow, one_mul]

/-- Taking the mirror Seifert matrix `-Vᵀ` preserves `Matrix.conwayPolynomial` on even sizes. -/
theorem conwayPolynomial_neg_transpose (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    (-Vᵀ).conwayPolynomial = V.conwayPolynomial := by
  rw [conwayPolynomial_neg Vᵀ h, Matrix.conwayPolynomial_transpose]

/-- Transposing an integral Seifert matrix preserves `seifertKnotDet`. -/
theorem seifertKnotDet_transpose (V : Matrix ι ι ℤ) :
    seifertKnotDet Vᵀ = seifertKnotDet V := by
  simp only [seifertKnotDet_eq_eval₂_neg_one, seifertAlexanderPoly_def, alexander_transpose]

/-- Negating an integral Seifert matrix preserves `seifertKnotDet`. -/
theorem seifertKnotDet_neg (V : Matrix ι ι ℤ) :
    seifertKnotDet (-V) = seifertKnotDet V := by
  have hmat : -V + (-V)ᵀ = -(V + Vᵀ) := by ext i j; simp; ring
  have hu : ((-1 : ℤ) ^ Fintype.card ι).natAbs = 1 := by
    rcases neg_one_pow_eq_or ℤ (Fintype.card ι) with h | h <;> simp [h]
  rw [seifertKnotDet_def, seifertKnotDet_def, hmat, Matrix.det_neg, Int.natAbs_mul, hu, one_mul]

/-- Taking the mirror Seifert matrix `-Vᵀ` preserves `seifertKnotDet`. -/
theorem seifertKnotDet_neg_transpose (V : Matrix ι ι ℤ) :
    seifertKnotDet (-Vᵀ) = seifertKnotDet V := by
  rw [seifertKnotDet_neg, seifertKnotDet_transpose]

/-- Transposing preserves `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_transpose_iff (V : Matrix ι ι R) :
    IsIntegralKnotSeifert Vᵀ ↔ IsIntegralKnotSeifert V := by
  simp only [isIntegralKnotSeifert_iff_eval₂_one, seifertAlexanderPoly_def, alexander_transpose]

/-- Negating preserves `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_neg_iff (V : Matrix ι ι R) :
    IsIntegralKnotSeifert (-V) ↔ IsIntegralKnotSeifert V := by
  rcases Nat.even_or_odd (Fintype.card ι) with he | ho
  · have hmat : -V - (-V)ᵀ = -(V - Vᵀ) := by ext i j; simp; ring
    rw [isIntegralKnotSeifert_iff, isIntegralKnotSeifert_iff, hmat, Matrix.det_neg,
      he.neg_one_pow, one_mul]
  · have h1 : (-V - (-V)ᵀ).det = 0 :=
      det_alternating_eq_zero_of_odd (-V - (-V)ᵀ) (fun i j ↦ by simp) (fun i ↦ by simp) ho
    have h2 : (V - Vᵀ).det = 0 :=
      det_alternating_eq_zero_of_odd (V - Vᵀ) (fun i j ↦ by simp) (fun i ↦ by simp) ho
    rw [isIntegralKnotSeifert_iff, isIntegralKnotSeifert_iff, h1, h2]

/-- Mirroring `-Vᵀ` preserves `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_neg_transpose_iff (V : Matrix ι ι R) :
    IsIntegralKnotSeifert (-Vᵀ) ↔ IsIntegralKnotSeifert V := by
  rw [isIntegralKnotSeifert_neg_iff, isIntegralKnotSeifert_transpose_iff]

end TransposeMirror

/-- Mirroring `-Vᵀ` negates the real Murasugi signature. -/
theorem signature_intCast_neg_transpose {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    Matrix.signature ((-Vᵀ).map ((↑) : ℤ → ℝ)) = -Matrix.signature (V.map ((↑) : ℤ → ℝ)) := by
  rw [show (-Vᵀ).map ((↑) : ℤ → ℝ) = -((V.map ((↑) : ℤ → ℝ))ᵀ) from by ext i j; simp,
    Matrix.signature_neg, Matrix.signature_transpose]

end SEquivalenceInvariance

section PalindromicSymmetry

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Coefficient symmetry `Δ_V[-k] = Δ_V[k]` for even-sized Seifert matrices. -/
theorem seifertAlexanderPoly_coeff_neg (V : Matrix ι ι R) (h : Even (Fintype.card ι)) (k : ℤ) :
    (seifertAlexanderPoly V).coeff (-k) = (seifertAlexanderPoly V).coeff k := by
  rcases h with ⟨g, hg⟩
  conv_rhs =>
    rw [seifertAlexanderPoly_def, ← TauCeti.KnotTheory.invert_alexander (g := g) V (by omega)]
  simp [seifertAlexanderPoly_def]

/-- For any knot Seifert matrix over a nontrivial commutative ring, the Alexander polynomial
is palindromic (`invert Δ_V = Δ_V`) and normalized at `1` (`Δ_V(1) = 1`). -/
theorem alexanderPoly_palindromic_evalOne_eq_one [Nontrivial R] {V : Matrix ι ι R}
    (hV : IsIntegralKnotSeifert V) :
    LaurentPolynomial.invert (seifertAlexanderPoly V) = seifertAlexanderPoly V ∧
    LaurentPolynomial.eval₂ (RingHom.id R) 1 (seifertAlexanderPoly V) = 1 := by
  obtain ⟨g, hg⟩ := hV.exists_card_eq_two_mul
  refine ⟨?_, ?_⟩
  · rw [seifertAlexanderPoly_def]; exact TauCeti.KnotTheory.invert_alexander (g := g) V hg
  · rw [seifertAlexanderPoly_def, TauCeti.KnotTheory.eval₂_one_alexander]; exact hV

/-- Coefficient symmetry for any knot Seifert matrix over a nontrivial commutative ring. -/
theorem IsIntegralKnotSeifert.coeff_neg [Nontrivial R] {V : Matrix ι ι R}
    (hV : IsIntegralKnotSeifert V) (k : ℤ) :
    (seifertAlexanderPoly V).coeff (-k) = (seifertAlexanderPoly V).coeff k :=
  seifertAlexanderPoly_coeff_neg V hV.even_card k

/-- Every integral knot Seifert matrix has odd, strictly positive knot determinant and
nonsingular symmetrization `V + Vᵀ`. -/
theorem alexanderPoly_evalNegOne_odd_knotDet {V : Matrix ι ι ℤ}
    (hV : IsIntegralKnotSeifert V) :
    Odd (seifertKnotDet V) ∧ 0 < seifertKnotDet V ∧ (V + Vᵀ).det ≠ 0 := by
  have hmod : ((V + Vᵀ).det : ZMod 2) = 1 := by
    have hmat : (Int.castRingHom (ZMod 2)).mapMatrix (V + Vᵀ) =
        (Int.castRingHom (ZMod 2)).mapMatrix (V - Vᵀ) := by
      ext i j; have h2 : (2 : ZMod 2) = 0 := rfl
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.transpose_apply, Int.coe_castRingHom]
      rw [← sub_eq_zero]
      calc ((V i j + V j i : ℤ) : ZMod 2) - ((V i j - V j i : ℤ) : ZMod 2)
          = 2 * (V j i : ZMod 2) := by push_cast; ring
        _ = 0 := by rw [h2, zero_mul]
    simpa [(isIntegralKnotSeifert_iff V).mp hV] using
      ((Int.castRingHom (ZMod 2)).map_det (V + Vᵀ)).trans
        ((congrArg Matrix.det hmat).trans ((Int.castRingHom (ZMod 2)).map_det (V - Vᵀ)).symm)
  have hne : (V + Vᵀ).det ≠ 0 := fun h0 ↦ by
    rw [h0, Int.cast_zero] at hmod; exact zero_ne_one hmod
  have hodd : Odd (seifertKnotDet V) := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ by
    have hdvd : (2 : ℤ) ∣ (V + Vᵀ).det := Int.dvd_natAbs.mp ⟨k, by
      rw [← seifertKnotDet_def, hk]; omega⟩
    exact one_ne_zero (hmod.symm.trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (V + Vᵀ).det 2).mpr (by exact_mod_cast hdvd)))
  exact ⟨hodd, seifertKnotDet_def V ▸ Int.natAbs_pos.mpr hne, hne⟩

/-- For a knot Seifert matrix, `Matrix.conwayPolynomial V` evaluates to `1` at `0`. -/
theorem conwayPolynomial_eval_zero_eq_one_of_isIntegralKnotSeifert {V : Matrix ι ι R}
    (hV : IsIntegralKnotSeifert V) : V.conwayPolynomial.eval 0 = 1 := by
  rw [eval_zero_conwayPolynomial]; exact hV

/-- For a knot Seifert matrix, the constant coefficient of `Matrix.conwayPolynomial V` is `1`. -/
theorem conwayPolynomial_coeff_zero_eq_one_of_isIntegralKnotSeifert {V : Matrix ι ι R}
    (hV : IsIntegralKnotSeifert V) : V.conwayPolynomial.coeff 0 = 1 := by
  rw [coeff_zero_conwayPolynomial]; exact hV

end PalindromicSymmetry

section ConnectedSum

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Connected-sum multiplicativity of `seifertAlexanderPoly` when the first summand has even
size. -/
theorem seifertAlexanderPoly_fromBlocks_zero (V : Matrix ι ι R) (W : Matrix κ κ R)
    (hV : Even (Fintype.card ι)) :
    seifertAlexanderPoly (Matrix.fromBlocks V 0 0 W) =
      seifertAlexanderPoly V * seifertAlexanderPoly W := by
  rcases hV with ⟨g, hg⟩
  simpa only [seifertAlexanderPoly_def] using
    TauCeti.KnotTheory.alexander_fromBlocks_zero (g := g) V W (by omega)

/-- Connected-sum multiplicativity of `Matrix.conwayPolynomial`. -/
theorem conwayPolynomial_fromBlocks_zero (V : Matrix ι ι R) (W : Matrix κ κ R) :
    (Matrix.fromBlocks V 0 0 W).conwayPolynomial = V.conwayPolynomial * W.conwayPolynomial := by
  refine ((Matrix.conwayPolynomial_eq_iff (Matrix.fromBlocks V 0 0 W)
    (V.conwayPolynomial * W.conwayPolynomial)).mpr ?_).symm
  have hmat : (Matrix.fromBlocks V 0 0 W).seifertConwayMatrix =
      Matrix.fromBlocks V.seifertConwayMatrix 0 0 W.seifertConwayMatrix := by
    ext (i | i) (j | j) <;> simp [Matrix.seifertConwayMatrix_apply]
  simp only [Polynomial.eval₂_mul, Matrix.eval₂_C_conwayPolynomial,
    Matrix.seifertConwayDeterminant_def, hmat, Matrix.det_fromBlocks_zero₂₁]

/-- Connected-sum multiplicativity of `seifertKnotDet`. -/
theorem seifertKnotDet_fromBlocks_zero (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ) :
    seifertKnotDet (Matrix.fromBlocks V 0 0 W) = seifertKnotDet V * seifertKnotDet W := by
  have hmat : Matrix.fromBlocks V 0 0 W + (Matrix.fromBlocks V 0 0 W)ᵀ =
      Matrix.fromBlocks (V + Vᵀ) 0 0 (W + Wᵀ) := by ext (i | i) (j | j) <;> simp
  simp only [seifertKnotDet_def, hmat, Matrix.det_fromBlocks_zero₂₁, Int.natAbs_mul]

/-- Block-diagonal sum of two knot Seifert matrices is a knot Seifert matrix. -/
theorem isIntegralKnotSeifert_fromBlocks_zero {V : Matrix ι ι R} {W : Matrix κ κ R}
    (hV : IsIntegralKnotSeifert V) (hW : IsIntegralKnotSeifert W) :
    IsIntegralKnotSeifert (Matrix.fromBlocks V 0 0 W) := by
  have hmat : Matrix.fromBlocks V 0 0 W - (Matrix.fromBlocks V 0 0 W)ᵀ =
      Matrix.fromBlocks (V - Vᵀ) 0 0 (W - Wᵀ) := by ext (i | i) (j | j) <;> simp
  rw [isIntegralKnotSeifert_iff, hmat, Matrix.det_fromBlocks_zero₂₁,
    (isIntegralKnotSeifert_iff V).mp hV, (isIntegralKnotSeifert_iff W).mp hW, mul_one]

end ConnectedSum

section ConnectedSumSignature

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
private lemma map_fromBlocks_zero_intCast_real (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ) :
    (Matrix.fromBlocks V 0 0 W).map ((↑) : ℤ → ℝ) =
      Matrix.fromBlocks (V.map ((↑) : ℤ → ℝ)) 0 0 (W.map ((↑) : ℤ → ℝ)) := by
  ext (i | i) (j | j) <;> simp

/-- Connected-sum additivity of `Matrix.signature` for real casts of integral matrices. -/
theorem signature_intCast_fromBlocks_zero (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ) :
    Matrix.signature ((Matrix.fromBlocks V 0 0 W).map ((↑) : ℤ → ℝ)) =
      Matrix.signature (V.map ((↑) : ℤ → ℝ)) + Matrix.signature (W.map ((↑) : ℤ → ℝ)) := by
  simp only [map_fromBlocks_zero_intCast_real, Matrix.signature_fromBlocks_zero]

/-- Connected-sum additivity of `tristramLevineSignature` for real casts of integral matrices. -/
theorem tristramLevineSignature_intCast_fromBlocks_zero (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ)
    (ω : ℂ) :
    TauCeti.KnotTheory.tristramLevineSignature ((Matrix.fromBlocks V 0 0 W).map ((↑) : ℤ → ℝ)) ω =
      TauCeti.KnotTheory.tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ω +
        TauCeti.KnotTheory.tristramLevineSignature (W.map ((↑) : ℤ → ℝ)) ω := by
  simp only [map_fromBlocks_zero_intCast_real,
    TauCeti.KnotTheory.tristramLevineSignature_fromBlocks_zero]

end ConnectedSumSignature

section DegreeGenusBounds

/-- The degree span of a Laurent polynomial: the difference between its maximum and minimum
supported exponents, or `0` if the polynomial is zero. -/
def laurentSpan {R : Type*} [Semiring R] (p : R[T;T⁻¹]) : ℕ :=
  if h : p.coeff.support.Nonempty then (p.coeff.support.max' h -
    p.coeff.support.min' h).toNat else 0

/-- Unapplied defining equation for `laurentSpan`. -/
theorem laurentSpan_def {R : Type*} [Semiring R] (p : R[T;T⁻¹]) :
    laurentSpan p =
      if h : p.coeff.support.Nonempty then
        (p.coeff.support.max' h - p.coeff.support.min' h).toNat
      else 0 := by rfl

/-- The zero Laurent polynomial has span `0`. -/
@[simp]
theorem laurentSpan_zero {R : Type*} [Semiring R] : laurentSpan (0 : R[T;T⁻¹]) = 0 := by
  simp [laurentSpan_def]

/-- If every supported exponent of `p` lies in `[a, b]`, then `laurentSpan p ≤ (b - a).toNat`. -/
theorem laurentSpan_le_of_support_bounds {R : Type*} [Semiring R] {p : R[T;T⁻¹]}
    {a b : ℤ} (hsub : ∀ k ∈ p.coeff.support, a ≤ k ∧ k ≤ b) :
    laurentSpan p ≤ (b - a).toNat := by
  rw [laurentSpan_def]; split_ifs with h
  · have hmax := (hsub _ (Finset.max'_mem _ h)).2; have hmin := (hsub _ (Finset.min'_mem _ h)).1
    exact Int.toNat_le_toNat (by omega)
  · exact Nat.zero_le _

/-- Any two elements `a, b` in the support of `p` give a lower bound `(b - a).toNat ≤ span p`. -/
theorem le_laurentSpan_of_mem_support {R : Type*} [Semiring R] {p : R[T;T⁻¹]}
    {a b : ℤ} (ha : a ∈ p.coeff.support) (hb : b ∈ p.coeff.support) :
    (b - a).toNat ≤ laurentSpan p := by
  have hne : p.coeff.support.Nonempty := ⟨a, ha⟩; rw [laurentSpan_def]; split_ifs
  have hmin := Finset.min'_le _ _ ha; have hmax := Finset.le_max' _ _ hb
  exact Int.toNat_le_toNat (by omega)

/-- Every constant Laurent polynomial has span `0`. -/
@[simp]
theorem laurentSpan_C {R : Type*} [Semiring R] (r : R) :
    laurentSpan (LaurentPolynomial.C r) = 0 := by
  simpa using laurentSpan_le_of_support_bounds (a := 0) (b := 0) fun k hk ↦ by
    have h := Finsupp.mem_support_iff.mp hk
    by_cases hk0 : k = 0 <;> simp_all [LaurentPolynomial.C_apply]

/-- The unit Laurent polynomial `1` has span `0`. -/
@[simp]
theorem laurentSpan_one {R : Type*} [Semiring R] : laurentSpan (1 : R[T;T⁻¹]) = 0 := by
  rw [← map_one LaurentPolynomial.C]; exact laurentSpan_C 1

/-- Every monomial `T n` has span `0`. -/
@[simp]
theorem laurentSpan_T {R : Type*} [Semiring R] (n : ℤ) :
    laurentSpan (LaurentPolynomial.T n : R[T;T⁻¹]) = 0 := by
  simpa using laurentSpan_le_of_support_bounds (a := n) (b := n) fun k hk ↦ by
    have h := Finsupp.mem_support_iff.mp hk
    by_cases hkn : n = k <;> simp_all [LaurentPolynomial.T_apply]

section SupportBounds

private lemma coeff_eq_zero_of_support_bounds {R : Type*} [Semiring R] {p : R[T;T⁻¹]} {a b k : ℤ}
    (hp : ∀ m ∈ p.coeff.support, a ≤ m ∧ m ≤ b) (hk : k < a ∨ b < k) : p.coeff k = 0 := by
  by_contra hne; have hm := hp k (Finsupp.mem_support_iff.mpr hne); omega

private lemma support_add_bounds {R : Type*} [Semiring R] {p q : R[T;T⁻¹]} {a b : ℤ}
    (hp : ∀ k ∈ p.coeff.support, a ≤ k ∧ k ≤ b)
    (hq : ∀ k ∈ q.coeff.support, a ≤ k ∧ k ≤ b) :
    ∀ k ∈ (p + q).coeff.support, a ≤ k ∧ k ≤ b := fun k hk ↦ by
  have hne : p.coeff k + q.coeff k ≠ 0 := by
    simpa [AddMonoidAlgebra.coeff_add] using Finsupp.mem_support_iff.mp hk
  by_cases h1 : p.coeff k = 0
  · rw [h1, zero_add] at hne; exact hq k (Finsupp.mem_support_iff.mpr hne)
  · exact hp k (Finsupp.mem_support_iff.mpr h1)

private lemma support_sub_bounds {R : Type*} [Ring R] {p q : R[T;T⁻¹]} {a b : ℤ}
    (hp : ∀ k ∈ p.coeff.support, a ≤ k ∧ k ≤ b)
    (hq : ∀ k ∈ q.coeff.support, a ≤ k ∧ k ≤ b) :
    ∀ k ∈ (p - q).coeff.support, a ≤ k ∧ k ≤ b := fun k hk ↦ by
  have hne : p.coeff k - q.coeff k ≠ 0 := by
    simpa [AddMonoidAlgebra.coeff_sub] using Finsupp.mem_support_iff.mp hk
  by_cases h1 : p.coeff k = 0
  · rw [h1, zero_sub, neg_ne_zero] at hne; exact hq k (Finsupp.mem_support_iff.mpr hne)
  · exact hp k (Finsupp.mem_support_iff.mpr h1)

private lemma support_mul_bounds {R : Type*} [Semiring R] {p q : R[T;T⁻¹]}
    {a₁ b₁ a₂ b₂ : ℤ}
    (hp : ∀ k ∈ p.coeff.support, a₁ ≤ k ∧ k ≤ b₁)
    (hq : ∀ k ∈ q.coeff.support, a₂ ≤ k ∧ k ≤ b₂) :
    ∀ k ∈ (p * q).coeff.support, a₁ + a₂ ≤ k ∧ k ≤ b₁ + b₂ := fun k hk ↦ by
  have hne : (p * q).coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
  rw [AddMonoidAlgebra.coeff_mul] at hne
  by_contra hnot; apply hne
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun m₁ hm₁ ↦ ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
  have h1 := hp m₁ hm₁; have h2 := hq m₂ hm₂; simp [show m₁ + m₂ ≠ k by omega]

private lemma support_sum_bounds {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[T;T⁻¹]) {a b : ℤ}
    (hf : ∀ i ∈ s, ∀ k ∈ (f i).coeff.support, a ≤ k ∧ k ≤ b) :
    ∀ k ∈ (∑ i ∈ s, f i).coeff.support, a ≤ k ∧ k ≤ b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs]
    exact support_add_bounds (hf x (Finset.mem_insert_self x s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma support_prod_bounds {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[T;T⁻¹]) {a b : ℤ}
    (hf : ∀ i ∈ s, ∀ k ∈ (f i).coeff.support, a ≤ k ∧ k ≤ b) :
    ∀ k ∈ (∏ i ∈ s, f i).coeff.support, (s.card : ℤ) * a ≤ k ∧ k ≤ (s.card : ℤ) * b := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k hk
    have hcoeff : (1 : R[T;T⁻¹]).coeff k ≠ 0 := by simpa using Finsupp.mem_support_iff.mp hk
    rw [LaurentPolynomial.coeff_one] at hcoeff
    by_cases hk0 : k = 0 <;> simp_all
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.card_insert_of_notMem hxs]
    have hmul := support_mul_bounds (hf x (Finset.mem_insert_self x s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
    intro k hk; have hm := hmul k hk; push_cast; exact ⟨by linarith, by linarith⟩

private lemma support_T_bounds {R : Type*} [Semiring R] (n : ℤ) :
    ∀ k ∈ (LaurentPolynomial.T n : R[T;T⁻¹]).coeff.support, n ≤ k ∧ k ≤ n := fun k hk ↦ by
  have h := Finsupp.mem_support_iff.mp hk
  by_cases hkn : n = k <;> simp_all [LaurentPolynomial.T_apply]

private lemma support_C_bounds {R : Type*} [Semiring R] (r : R) {a b : ℤ}
    (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∀ k ∈ (LaurentPolynomial.C r).coeff.support, a ≤ k ∧ k ≤ b := fun k hk ↦ by
  have h := Finsupp.mem_support_iff.mp hk
  by_cases hk0 : k = 0 <;> simp_all [LaurentPolynomial.C_apply]

private lemma support_unitsInt_smul_bounds {R : Type*} [Ring R] (u : ℤˣ) {p : R[T;T⁻¹]}
    {a b : ℤ} (hp : ∀ k ∈ p.coeff.support, a ≤ k ∧ k ≤ b) :
    ∀ k ∈ (u • p).coeff.support, a ≤ k ∧ k ≤ b := fun k hk ↦ by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact hp k (by simpa using hk)
  · have hne : p.coeff k ≠ 0 := by
      simpa [AddMonoidAlgebra.coeff_neg] using Finsupp.mem_support_iff.mp hk
    exact hp k (Finsupp.mem_support_iff.mpr hne)

private lemma support_alexanderMatrix_entry_bounds {R ι : Type*} [CommRing R]
    (V : Matrix ι ι R) (i j : ι) :
    ∀ k ∈ (TauCeti.KnotTheory.alexanderMatrix V i j).coeff.support, 0 ≤ k ∧ k ≤ 1 := by
  rw [TauCeti.KnotTheory.alexanderMatrix_apply]
  refine support_sub_bounds ?_ (support_C_bounds (V j i) (by omega) (by omega))
  have hmul := support_mul_bounds (support_T_bounds (R := R) 1)
    (support_C_bounds (V i j) (a := 0) (b := 0) le_rfl le_rfl)
  exact fun k hk ↦ by have h := hmul k hk; omega

/-- Every entry of the unnormalized Alexander matrix `t V - Vᵀ` has support in `[0, 1]`,
so its determinant has support contained in `[0, |ι|]`. -/
theorem det_alexanderMatrix_support_bounds {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (V : Matrix ι ι R) :
    ∀ k ∈ (TauCeti.KnotTheory.alexanderMatrix V).det.coeff.support,
      0 ≤ k ∧ k ≤ (Fintype.card ι : ℤ) := by
  rw [Matrix.det_apply]
  refine support_sum_bounds Finset.univ _ fun σ _ ↦
    support_unitsInt_smul_bounds (Equiv.Perm.sign σ) ?_
  simpa [Finset.card_univ] using support_prod_bounds Finset.univ
    (fun i : ι ↦ TauCeti.KnotTheory.alexanderMatrix V (σ i) i)
    (fun i _ ↦ support_alexanderMatrix_entry_bounds V (σ i) i)

/-- For a Seifert matrix `V` of size `2 * g`, the support of `seifertAlexanderPoly V` lies in
`[-g, g]`. -/
theorem seifertAlexanderPoly_support_bounds {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {g : ℕ} (V : Matrix ι ι R) (h : Fintype.card ι = 2 * g) :
    ∀ k ∈ (seifertAlexanderPoly V).coeff.support, -(g : ℤ) ≤ k ∧ k ≤ (g : ℤ) := by
  rw [seifertAlexanderPoly_def, TauCeti.KnotTheory.alexander_eq_of_card V h]
  have hdet := det_alexanderMatrix_support_bounds V
  rw [h] at hdet
  have hmul := support_mul_bounds (support_T_bounds (R := R) (-(g : ℤ))) hdet
  intro k hk
  have hm := hmul k hk
  push_cast at hm
  omega

/-- Coefficients of `seifertAlexanderPoly V` vanish below `-g` when `V` has size `2 * g`. -/
theorem seifertAlexanderPoly_coeff_eq_zero_of_lt {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {g : ℕ} (V : Matrix ι ι R) (h : Fintype.card ι = 2 * g)
    {k : ℤ} (hk : k < -(g : ℤ)) :
    (seifertAlexanderPoly V).coeff k = 0 :=
  coeff_eq_zero_of_support_bounds (seifertAlexanderPoly_support_bounds V h) (Or.inl hk)

/-- Coefficients of `seifertAlexanderPoly V` vanish above `g` when `V` has size `2 * g`. -/
theorem seifertAlexanderPoly_coeff_eq_zero_of_gt {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {g : ℕ} (V : Matrix ι ι R) (h : Fintype.card ι = 2 * g)
    {k : ℤ} (hk : (g : ℤ) < k) :
    (seifertAlexanderPoly V).coeff k = 0 :=
  coeff_eq_zero_of_support_bounds (seifertAlexanderPoly_support_bounds V h) (Or.inr hk)

/-- Seifert genus lower bound: for any `2g × 2g` Seifert matrix `V`, the degree span of
`seifertAlexanderPoly V` is at most `2 * g`. -/
theorem laurentSpan_seifertAlexanderPoly_le {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {g : ℕ} (V : Matrix ι ι R) (h : Fintype.card ι = 2 * g) :
    laurentSpan (seifertAlexanderPoly V) ≤ 2 * g := by
  have hle := laurentSpan_le_of_support_bounds (seifertAlexanderPoly_support_bounds V h)
  have htoNat : ((g : ℤ) - -(g : ℤ)).toNat = 2 * g := by omega
  omega

/-- `S`-equivalence form of the Seifert genus lower bound: if `V` is `S`-equivalent to a
matrix of size `2 * g`, then `laurentSpan (seifertAlexanderPoly V.2) ≤ 2 * g`. -/
theorem seifertGenus_lower_bound {V : TauCeti.KnotTheory.IntegralSquareMatrix} {g : ℕ}
    {W : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ}
    (h : V.SEquivalent ⟨2 * g, W⟩) :
    laurentSpan (seifertAlexanderPoly V.2) ≤ 2 * g := by
  rw [seifertAlexanderPoly_def, h.alexander_eq, ← seifertAlexanderPoly_def]
  exact laurentSpan_seifertAlexanderPoly_le W (Fintype.card_fin (2 * g))

private lemma support_conwayVar_pow_bounds {R : Type*} [CommRing R] (k : ℕ) :
    ∀ m ∈ ((T (-1) - T 1 : R[T;T⁻¹]) ^ k).coeff.support, -(k : ℤ) ≤ m ∧ m ≤ (k : ℤ) := by
  have h1 : ∀ m ∈ (T (-1) - T 1 : R[T;T⁻¹]).coeff.support, (-1 : ℤ) ≤ m ∧ m ≤ 1 :=
    support_sub_bounds (fun m hm ↦ by have := support_T_bounds (R := R) (-1) m hm; omega)
      (fun m hm ↦ by have := support_T_bounds (R := R) 1 m hm; omega)
  simpa [Finset.prod_const, Finset.card_range] using
    support_prod_bounds (Finset.range k) (fun _ ↦ (T (-1) - T 1 : R[T;T⁻¹])) (fun _ _ ↦ h1)

private lemma coeff_conwayVar_pow_neg_self {R : Type*} [CommRing R] (k : ℕ) :
    ((T (-1) - T 1 : R[T;T⁻¹]) ^ k).coeff (-(k : ℤ)) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      LaurentPolynomial.coeff_T_mul, LaurentPolynomial.coeff_T_mul]
    have h1 : -((k + 1 : ℕ) : ℤ) - -1 = -(k : ℤ) := by omega
    have h2 : ((T (-1) - T 1 : R[T;T⁻¹]) ^ k).coeff (-((k + 1 : ℕ) : ℤ) - 1) = 0 :=
      coeff_eq_zero_of_support_bounds (support_conwayVar_pow_bounds (R := R) k) (Or.inl (by omega))
    rw [h1, ih, h2, sub_zero]

private lemma coeff_eval₂_C_conwayVar_neg_natDegree {R : Type*} [CommRing R] (p : R[X]) :
    (Polynomial.eval₂ LaurentPolynomial.C (T (-1) - T 1) p).coeff (-(p.natDegree : ℤ)) =
      p.leadingCoeff := by
  rw [Polynomial.eval₂_eq_sum_range, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range p.natDegree,
      (LaurentPolynomial.C (p.coeff k) * (T (-1) - T 1 : R[T;T⁻¹]) ^ k).coeff
        (-(p.natDegree : ℤ)) = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hlt : k < p.natDegree := Finset.mem_range.mp hk
    exact coeff_eq_zero_of_support_bounds
      (support_mul_bounds (support_C_bounds (p.coeff k) (a := 0) (b := 0) le_rfl le_rfl)
        (support_conwayVar_pow_bounds (R := R) k)) (Or.inl (by omega))
  rw [hzero, zero_add, LaurentPolynomial.coeff_C_mul, coeff_conwayVar_pow_neg_self, mul_one,
    Polynomial.leadingCoeff]

private lemma support_seifertConwayMatrix_entry_bounds {R ι : Type*} [CommRing R]
    (V : Matrix ι ι R) (i j : ι) :
    ∀ k ∈ (V.seifertConwayMatrix i j).coeff.support, (-1 : ℤ) ≤ k ∧ k ≤ 1 := by
  rw [Matrix.seifertConwayMatrix_apply]
  refine support_sub_bounds ?_ ?_
  · intro k hk
    have := support_mul_bounds (support_T_bounds (R := R) 1)
      (support_C_bounds (V i j) (a := 0) (b := 0) le_rfl le_rfl) k hk
    omega
  · intro k hk
    have := support_mul_bounds (support_T_bounds (R := R) (-1))
      (support_C_bounds (V j i) (a := 0) (b := 0) le_rfl le_rfl) k hk
    omega

private lemma support_seifertConwayDeterminant_bounds {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (V : Matrix ι ι R) :
    ∀ k ∈ V.seifertConwayDeterminant.coeff.support,
      -(Fintype.card ι : ℤ) ≤ k ∧ k ≤ (Fintype.card ι : ℤ) := by
  rw [Matrix.seifertConwayDeterminant_def, Matrix.det_apply]
  refine support_sum_bounds Finset.univ _ fun σ _ ↦
    support_unitsInt_smul_bounds (Equiv.Perm.sign σ) ?_
  simpa [Finset.card_univ] using support_prod_bounds Finset.univ
    (fun i : ι ↦ V.seifertConwayMatrix (σ i) i)
    (fun i _ ↦ support_seifertConwayMatrix_entry_bounds V (σ i) i)

/-- Degree bound for the Conway polynomial: `natDegree V.conwayPolynomial ≤ |ι|`. -/
theorem natDegree_conwayPolynomial_le_card {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (V : Matrix ι ι R) :
    V.conwayPolynomial.natDegree ≤ Fintype.card ι := by
  by_cases hzero : V.conwayPolynomial = 0
  · simp [hzero]
  · have hcoeff : V.seifertConwayDeterminant.coeff (-(V.conwayPolynomial.natDegree : ℤ)) ≠
        0 := by
      rw [← Matrix.eval₂_C_conwayPolynomial V]
      simpa only [coeff_eval₂_C_conwayVar_neg_natDegree]
        using Polynomial.leadingCoeff_ne_zero.mpr hzero
    have hm := support_seifertConwayDeterminant_bounds V _ (Finsupp.mem_support_iff.mpr hcoeff)
    omega

/-- Genus degree bound: when `V` has size `2 * g`, `V.conwayPolynomial.natDegree ≤ 2 * g`. -/
theorem natDegree_conwayPolynomial_le {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {g : ℕ} (V : Matrix ι ι R) (h : Fintype.card ι = 2 * g) :
    V.conwayPolynomial.natDegree ≤ 2 * g := by
  rw [← h]; exact natDegree_conwayPolynomial_le_card V

end SupportBounds

end DegreeGenusBounds

section ExplicitComputations

open TauCeti.KnotTheory

/-! ### Unknot (`Fin 0`) -/

/-- The empty `0 × 0` matrix is an integral knot Seifert matrix (for the unknot). -/
theorem isIntegralKnotSeifert_unknot :
    IsIntegralKnotSeifert (0 : Matrix (Fin 0) (Fin 0) ℤ) :=
  isIntegralKnotSeifert_of_isEmpty _

/-- Knot determinant of the unknot is `1`. -/
theorem seifertKnotDet_unknot :
    seifertKnotDet (0 : Matrix (Fin 0) (Fin 0) ℤ) = 1 :=
  seifertKnotDet_of_isEmpty _

/-- Laurent span of the unknot Alexander polynomial is `0`. -/
theorem laurentSpan_seifertAlexanderPoly_unknot :
    laurentSpan (seifertAlexanderPoly (0 : Matrix (Fin 0) (Fin 0) ℤ)) = 0 := by
  rw [seifertAlexanderPoly_def, alexander_of_isEmpty, laurentSpan_one]

/-! ### Trefoil Knot -/

/-- `trefoilSeifertMatrix` satisfies `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_trefoil : IsIntegralKnotSeifert trefoilSeifertMatrix := by
  rw [isIntegralKnotSeifert_iff, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.transpose_apply, trefoilSeifertMatrix_apply]; decide

/-- Knot determinant of the trefoil is `3`. -/
@[simp]
theorem seifertKnotDet_trefoil : seifertKnotDet trefoilSeifertMatrix = 3 := by
  rw [seifertKnotDet_def, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.transpose_apply, trefoilSeifertMatrix_apply]; decide

/-- The trefoil attains the genus-1 Seifert bound `laurentSpan Δ = 2`. -/
theorem laurentSpan_seifertAlexanderPoly_trefoil :
    laurentSpan (seifertAlexanderPoly trefoilSeifertMatrix) = 2 := by
  have hle := laurentSpan_seifertAlexanderPoly_le (g := 1) trefoilSeifertMatrix rfl
  have h1 : (1 : ℤ) ∈ (seifertAlexanderPoly trefoilSeifertMatrix).coeff.support := by
    rw [Finsupp.mem_support_iff, seifertAlexanderPoly_def, alexander_trefoilSeifertMatrix]
    simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      LaurentPolynomial.T_apply, LaurentPolynomial.coeff_one]
  have hm1 : (-1 : ℤ) ∈ (seifertAlexanderPoly trefoilSeifertMatrix).coeff.support := by
    rw [Finsupp.mem_support_iff, seifertAlexanderPoly_def, alexander_trefoilSeifertMatrix]
    simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      LaurentPolynomial.T_apply, LaurentPolynomial.coeff_one]
  have hge := le_laurentSpan_of_mem_support hm1 h1; omega

/-! ### Figure-Eight Knot -/

/-- `figureEightSeifertMatrix` satisfies `IsIntegralKnotSeifert`. -/
theorem isIntegralKnotSeifert_figureEight : IsIntegralKnotSeifert figureEightSeifertMatrix := by
  rw [isIntegralKnotSeifert_iff, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.transpose_apply, figureEightSeifertMatrix_apply]; decide

/-- Knot determinant of the figure-eight knot is `5`. -/
@[simp]
theorem seifertKnotDet_figureEight : seifertKnotDet figureEightSeifertMatrix = 5 := by
  rw [seifertKnotDet_def, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.transpose_apply, figureEightSeifertMatrix_apply]; decide

/-- The figure-eight knot attains the genus-1 Seifert bound `laurentSpan Δ = 2`. -/
theorem laurentSpan_seifertAlexanderPoly_figureEight :
    laurentSpan (seifertAlexanderPoly figureEightSeifertMatrix) = 2 := by
  have hle := laurentSpan_seifertAlexanderPoly_le (g := 1) figureEightSeifertMatrix rfl
  have h3 : (3 : ℤ[T;T⁻¹]) = LaurentPolynomial.C 3 := by simp
  have h1 : (1 : ℤ) ∈ (seifertAlexanderPoly figureEightSeifertMatrix).coeff.support := by
    rw [Finsupp.mem_support_iff, seifertAlexanderPoly_def, alexander_figureEightSeifertMatrix, h3]
    simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg,
      LaurentPolynomial.T_apply]
  have hm1 : (-1 : ℤ) ∈ (seifertAlexanderPoly figureEightSeifertMatrix).coeff.support := by
    rw [Finsupp.mem_support_iff, seifertAlexanderPoly_def, alexander_figureEightSeifertMatrix, h3]
    simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg,
      LaurentPolynomial.T_apply]
  have hge := le_laurentSpan_of_mem_support hm1 h1; omega

/-! ### Connected Sum of Trefoil and Figure-Eight Knot -/

/-- The block-diagonal connected sum of the trefoil and figure-eight Seifert matrices is a
knot Seifert matrix. -/
theorem isIntegralKnotSeifert_trefoil_connectedSum_figureEight :
    IsIntegralKnotSeifert (Matrix.fromBlocks trefoilSeifertMatrix 0 0 figureEightSeifertMatrix) :=
  isIntegralKnotSeifert_fromBlocks_zero isIntegralKnotSeifert_trefoil
    isIntegralKnotSeifert_figureEight

/-- The connected sum of the trefoil and figure-eight knot has determinant `15`. -/
@[simp]
theorem seifertKnotDet_trefoil_connectedSum_figureEight :
    seifertKnotDet (Matrix.fromBlocks trefoilSeifertMatrix 0 0 figureEightSeifertMatrix) = 15 := by
  rw [seifertKnotDet_fromBlocks_zero, seifertKnotDet_trefoil, seifertKnotDet_figureEight]

/-- The connected sum of the trefoil and figure-eight knot has signature `-2`. -/
theorem signature_intCast_trefoil_connectedSum_figureEight :
    Matrix.signature
        ((Matrix.fromBlocks trefoilSeifertMatrix 0 0 figureEightSeifertMatrix).map
          ((↑) : ℤ → ℝ)) = -2 := by
  rw [signature_intCast_fromBlocks_zero, signature_trefoilSeifertMatrix,
    signature_figureEightSeifertMatrix]
  ring

/-- Conway polynomial of the connected sum of the trefoil and figure-eight knot is `1 - z⁴`. -/
theorem conwayPolynomial_trefoil_connectedSum_figureEight :
    (Matrix.fromBlocks trefoilSeifertMatrix 0 0 figureEightSeifertMatrix).conwayPolynomial =
      1 - Polynomial.X ^ 4 := by
  rw [conwayPolynomial_fromBlocks_zero, conwayPolynomial_trefoilSeifertMatrix,
    conwayPolynomial_figureEightSeifertMatrix]
  ring

/-! ### Negative and Separation Witnesses -/

/-- The `2 × 2` zero matrix is not an integral knot Seifert matrix. -/
theorem not_isIntegralKnotSeifert_zero_fin_two :
    ¬ IsIntegralKnotSeifert (0 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [isIntegralKnotSeifert_iff, transpose_zero, sub_zero, Matrix.det_fin_two]; decide

/-- The trefoil and figure-eight knots have distinct Alexander polynomials. -/
theorem seifertAlexanderPoly_trefoil_ne_figureEight :
    seifertAlexanderPoly trefoilSeifertMatrix ≠ seifertAlexanderPoly figureEightSeifertMatrix := by
  intro h; have h1 := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) h
  have h3 : (3 : ℤ[T;T⁻¹]) = LaurentPolynomial.C 3 := by simp
  rw [seifertAlexanderPoly_def, seifertAlexanderPoly_def, alexander_trefoilSeifertMatrix,
    alexander_figureEightSeifertMatrix, h3] at h1
  simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg,
    LaurentPolynomial.T_apply, LaurentPolynomial.coeff_one] at h1

/-- The trefoil and figure-eight knots have distinct knot determinants. -/
theorem seifertKnotDet_trefoil_ne_figureEight :
    seifertKnotDet trefoilSeifertMatrix ≠ seifertKnotDet figureEightSeifertMatrix := by
  rw [seifertKnotDet_trefoil, seifertKnotDet_figureEight]; decide

/-- The trefoil and figure-eight Seifert matrices are not `S`-equivalent. -/
theorem not_sEquivalent_trefoil_figureEight :
    ¬ IntegralSquareMatrix.SEquivalent ⟨2, trefoilSeifertMatrix⟩ ⟨2, figureEightSeifertMatrix⟩ :=
  fun h ↦ seifertKnotDet_trefoil_ne_figureEight (seifertKnotDet_eq_of_sEquivalent h)

end ExplicitComputations

end KnotTheory.BraidSeifertHomfly
