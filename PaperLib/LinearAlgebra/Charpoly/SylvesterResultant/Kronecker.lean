module

public import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Universal Sylvester Resultant Formulas and Spectral Invariance for Kronecker Matrices

Characteristic-free Sylvester resultant identities for determinants, characteristic polynomials, and
reversed characteristic polynomials of Kronecker products `A ⊗ₖ B`, Kronecker sums
`A.kroneckerSum B`, and Kronecker differences `A ⊗ₖ 1 - 1 ⊗ₖ B` over arbitrary commutative rings,
established by specialization from generic matrices over `ℤ[X_{i,j}, Y_{k,l}]`, together with
consequent spectral-invariance theorems.

## Main declarations

* `Matrix.det_kronecker_sub_eq_resultant`, `Matrix.det_kroneckerSum_eq_resultant`: universal
  Sylvester resultant formulas for `det (A ⊗ₖ 1 - 1 ⊗ₖ B)` and `det (A.kroneckerSum B)`.
* `Matrix.charpoly_kroneckerSum_eq_resultant`, `Matrix.charpoly_kronecker_sub_eq_resultant`,
  `Matrix.charpoly_kronecker_eq_resultant`, `Matrix.charpolyRev_kronecker_eq_resultant`:
  universal resultant formulas for the characteristic and reversed characteristic polynomials of
  Kronecker sums, differences, and products over arbitrary commutative rings.
* `Matrix.charpoly_kronecker_eq_of_charpoly_eq`, `Matrix.charpoly_kroneckerSum_eq_of_charpoly_eq`,
  `Matrix.charpoly_kronecker_sub_eq_of_charpoly_eq`: spectral invariance of Kronecker products,
  sums, and differences over arbitrary commutative rings.
-/

public section

namespace Matrix

open Polynomial
open scoped Kronecker

/-! ### 1. Universal Sylvester resultant formulas and spectral invariance -/

section ResultantHelpers

private lemma scaleRoots_multiset_prod_X_sub_C {R : Type*} [CommRing R]
    (s : Multiset R) (α : R) :
    ((s.map fun β ↦ X - C β).prod).scaleRoots α =
      (s.map fun β ↦ X - C (α * β)).prod := by
  cases subsingleton_or_nontrivial R with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_scaleRoots',
        X_sub_C_scaleRoots, ih, Multiset.map_cons, Multiset.prod_cons, mul_comm b α]
      rw [(monic_X_sub_C b).leadingCoeff,
        (monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).leadingCoeff, mul_one]
      exact one_ne_zero

private lemma eval_C_homogenizeRev_charpolyRev {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (B : Matrix n n R) (α : R) :
    (homogenizeRev (Fintype.card n) B.charpolyRev).eval (C α) = B.charpoly.scaleRoots α := by
  nontriviality R
  rw [B.charpolyRev_eq_reflect, eval_C_homogenizeRev_reflect]
  ext j
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hj
  · rw [coeff_scaleRoots, charpoly_natDegree_eq_dim]
  · have hgt : B.charpoly.natDegree < j := by rw [charpoly_natDegree_eq_dim]; omega
    rw [coeff_scaleRoots, coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

private lemma natDegree_comp_C_X_sub_X_le {R : Type*} [CommRing R] (P : R[X]) :
    ((P.map C).comp (C X - X)).natDegree ≤ P.natDegree := by
  refine natDegree_comp_le.trans ?_
  have hdeg : (C (X : R[X]) - X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C _).trans_le (Nat.zero_le 1)) natDegree_X_le)
  exact (Nat.mul_le_mul_left _ hdeg).trans (by rw [mul_one]; exact natDegree_map_le)

private lemma natDegree_comp_X_sub_C_X_le {R : Type*} [CommRing R] (P : R[X]) :
    ((P.map C).comp (X - C X)).natDegree ≤ P.natDegree := by
  refine natDegree_comp_le.trans ?_
  have hdeg : ((X : R[X][X]) - C X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le natDegree_X_le ((natDegree_C _).trans_le (Nat.zero_le 1)))
  exact (Nat.mul_le_mul_left _ hdeg).trans (by rw [mul_one]; exact natDegree_map_le)

private lemma map_mapRingHom_map_C {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (P : R[X]) :
    (P.map C).map (Polynomial.mapRingHom φ) = (P.map φ).map C := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext r; simp

private lemma map_comp_map_C {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (P : R[X]) (Q : R[X][X]) :
    ((P.map C).comp Q).map (Polynomial.mapRingHom φ) =
      ((P.map φ).map C).comp (Q.map (Polynomial.mapRingHom φ)) := by
  rw [Polynomial.map_comp, map_mapRingHom_map_C]

private lemma roots_of_eq_prod_map_X_sub_C {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] [IsDomain K] {M : Matrix ι ι K} {s : Multiset K}
    (hcp : M.charpoly = (s.map fun x ↦ X - C x).prod) :
    M.charpoly.Splits ∧ M.charpoly.roots = s :=
  ⟨hcp ▸ Splits.multisetProd fun f hf ↦ by
      obtain ⟨_, -, rfl⟩ := Multiset.mem_map.1 hf; exact Splits.X_sub_C _,
   by rw [hcp, roots_multiset_prod_X_sub_C]⟩

private lemma resultant_charpoly_map_C_eq_prod_eval {m K : Type*} [Fintype m] [DecidableEq m]
    [Field K] [IsAlgClosed K] (A : Matrix m m K) {G : K[X][X]} {q : ℕ} (hdeg : G.natDegree ≤ q) :
    (A.charpoly.map C).resultant G (Fintype.card m) q =
      (A.charpoly.roots.map fun α ↦ G.eval (C α)).prod := by
  have hA := IsAlgClosed.splits A.charpoly
  have hm := A.charpoly_monic.map (C : K →+* K[X])
  have hdimA : (A.charpoly.map (C : K →+* K[X])).natDegree = Fintype.card m :=
    (A.charpoly_monic.natDegree_map C).trans (charpoly_natDegree_eq_dim A)
  rw [← hdimA, resultant_eq_prod_eval _ _ _ hdeg (hA.map C), hm.leadingCoeff, one_pow, one_mul,
    hA.roots_map_of_injective C_injective, Multiset.map_map]
  rfl

private lemma det_kronecker_sub_eq_resultant_of_isAlgClosed {m n K : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K] [IsAlgClosed K]
    (A : Matrix m m K) (B : Matrix n n K) :
    (A ⊗ₖ (1 : Matrix n n K) - (1 : Matrix m m K) ⊗ₖ B).det =
      A.charpoly.resultant B.charpoly (Fintype.card m) (Fintype.card n) := by
  have hA := IsAlgClosed.splits A.charpoly
  have hB := IsAlgClosed.splits B.charpoly
  obtain ⟨hsplits, hroots⟩ := roots_of_eq_prod_map_X_sub_C
    (s := (A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq : K × K ↦ pq.1 - pq.2)
    (by simpa [Multiset.map_map] using charpoly_kronecker_sub_of_splits hA hB)
  rw [det_eq_prod_roots_charpoly_of_splits hsplits, hroots,
    ← charpoly_natDegree_eq_dim A, ← charpoly_natDegree_eq_dim B]
  exact (resultant_eq_prod_roots_sub A.charpoly B.charpoly A.charpoly_monic B.charpoly_monic
    hA hB).symm

private lemma charpoly_kroneckerSum_eq_resultant_of_isAlgClosed {m n K : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K] [IsAlgClosed K]
    (A : Matrix m m K) (B : Matrix n n K) :
    (A.kroneckerSum B).charpoly =
      (A.charpoly.map C).resultant ((B.charpoly.map C).comp (C X - X))
        (Fintype.card m) (Fintype.card n) := by
  have hB := IsAlgClosed.splits B.charpoly
  rw [charpoly_kroneckerSum_of_splits (IsAlgClosed.splits _) hB,
    resultant_charpoly_map_C_eq_prod_eval A
      ((natDegree_comp_C_X_sub_X_le B.charpoly).trans (charpoly_natDegree_eq_dim B).le),
    Multiset.prod_map_product_eq_prod_prod]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ ?_)
  simp only [eval_comp, eval_sub, eval_C, eval_X]
  conv_rhs => rw [hB.eq_prod_roots_of_monic B.charpoly_monic]
  rw [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun _ _ ↦ by simp [sub_sub])

private lemma charpoly_kronecker_sub_eq_resultant_of_isAlgClosed {m n K : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K] [IsAlgClosed K]
    (A : Matrix m m K) (B : Matrix n n K) :
    (A ⊗ₖ (1 : Matrix n n K) - (1 : Matrix m m K) ⊗ₖ B).charpoly =
      (-1) ^ (Fintype.card m * Fintype.card n) *
        (A.charpoly.map C).resultant ((B.charpoly.map C).comp (X - C X))
          (Fintype.card m) (Fintype.card n) := by
  have hA := IsAlgClosed.splits A.charpoly
  have hB := IsAlgClosed.splits B.charpoly
  have hcardA : Multiset.card A.charpoly.roots = Fintype.card m :=
    (hA.natDegree_eq_card_roots.symm.trans (charpoly_natDegree_eq_dim A))
  have hcardB : Multiset.card B.charpoly.roots = Fintype.card n :=
    (hB.natDegree_eq_card_roots.symm.trans (charpoly_natDegree_eq_dim B))
  rw [charpoly_kronecker_sub_of_splits hA hB,
    resultant_charpoly_map_C_eq_prod_eval A
      ((natDegree_comp_X_sub_C_X_le B.charpoly).trans (charpoly_natDegree_eq_dim B).le),
    Multiset.prod_map_product_eq_prod_prod]
  have hinner (α : K) : eval (C α - X) (B.charpoly.map C) =
      (-1 : K[X]) ^ Fintype.card n * (B.charpoly.roots.map fun β ↦ X - C (α - β)).prod := by
    conv_lhs => rw [hB.eq_prod_roots_of_monic B.charpoly_monic]
    rw [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    have hneg : Multiset.map ((eval (C α - X) ∘ Polynomial.map C) ∘ fun x ↦ X - C x)
        B.charpoly.roots = B.charpoly.roots.map fun β ↦ (-1 : K[X]) * (X - C (α - β)) :=
      Multiset.map_congr rfl fun _ _ ↦ by simp; ring
    rw [hneg, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcardB]
  simp only [eval_comp, eval_sub, eval_X, eval_C, hinner, Multiset.prod_map_mul,
    Multiset.map_const', Multiset.prod_replicate, hcardA, ← pow_mul,
    mul_comm (Fintype.card n) (Fintype.card m)]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma charpoly_kronecker_eq_resultant_of_isAlgClosed {m n K : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K] [IsAlgClosed K]
    (A : Matrix m m K) (B : Matrix n n K) :
    (A ⊗ₖ B).charpoly =
      (A.charpoly.map C).resultant (homogenizeRev (Fintype.card n) B.charpolyRev)
        (Fintype.card m) (Fintype.card n) := by
  have hB := IsAlgClosed.splits B.charpoly
  rw [charpoly_kronecker_of_splits (IsAlgClosed.splits _) hB,
    resultant_charpoly_map_C_eq_prod_eval A
      (natDegree_homogenizeRev_le (Fintype.card n) B.charpolyRev),
    Multiset.prod_map_product_eq_prod_prod]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ ?_)
  rw [eval_C_homogenizeRev_charpolyRev]
  conv_rhs => rw [hB.eq_prod_roots_of_monic B.charpoly_monic]
  rw [scaleRoots_multiset_prod_X_sub_C]

private lemma charpolyRev_kronecker_eq_resultant_of_isAlgClosed {m n K : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K] [IsAlgClosed K]
    (A : Matrix m m K) (B : Matrix n n K) :
    (A ⊗ₖ B).charpolyRev =
      (A.charpoly.map C).resultant ((B.charpolyRev.map C).comp (C X * X))
        (Fintype.card m) (Fintype.card n) := by
  have hB := IsAlgClosed.splits B.charpoly
  obtain ⟨hsplits, hroots⟩ := roots_of_eq_prod_map_X_sub_C
    (s := (A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq : K × K ↦ pq.1 * pq.2)
    (by simpa [Multiset.map_map] using charpoly_kronecker_of_splits (IsAlgClosed.splits _) hB)
  have hdeg : ((B.charpolyRev.map C).comp (C X * X)).natDegree ≤ Fintype.card n := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (X : K[X]) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    exact (Nat.mul_le_mul_left _ h1).trans
      (by rw [mul_one]; exact natDegree_map_le.trans (natDegree_charpolyRev_le B))
  rw [charpolyRev_eq_prod_roots_charpoly_of_splits hsplits, hroots, Multiset.map_map,
    Multiset.prod_map_product_eq_prod_prod, resultant_charpoly_map_C_eq_prod_eval A hdeg]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ ?_)
  simp only [eval_comp, eval_mul, eval_C, eval_X]
  rw [charpolyRev_eq_prod_roots_charpoly_of_splits hB, Polynomial.map_multiset_prod,
    eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun _ _ ↦ by simp; ring)

private lemma map_kronecker_ringHom {m n R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ B).map φ = A.map φ ⊗ₖ B.map φ := by ext ⟨_, _⟩ ⟨_, _⟩; simp

private lemma map_kroneckerSum_ringHom {m n R S : Type*} [DecidableEq m] [DecidableEq n]
    [Semiring R] [Semiring S] (φ : R →+* S) (A : Matrix m m R) (B : Matrix n n R) :
    (A.kroneckerSum B).map φ = (A.map φ).kroneckerSum (B.map φ) := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [kroneckerSum_apply, apply_ite φ]

private lemma map_kronecker_sub_ringHom {m n R S : Type*} [DecidableEq m] [DecidableEq n]
    [Ring R] [Ring S] (φ : R →+* S) (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ (1 : Matrix n n R) - (1 : Matrix m m R) ⊗ₖ B).map φ = A.map φ ⊗ₖ 1 - 1 ⊗ₖ B.map φ := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.one_apply, apply_ite φ]

end ResultantHelpers

section UniversalResultant

private noncomputable def univMatLeft (m n : Type*) :
    Matrix m m (MvPolynomial (m × m ⊕ n × n) ℤ) :=
  Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))

private noncomputable def univMatRight (m n : Type*) :
    Matrix n n (MvPolynomial (m × m ⊕ n × n) ℤ) :=
  Matrix.of fun i j ↦ MvPolynomial.X (Sum.inr (i, j))

private noncomputable def univAlgClosureHom (m n : Type*) :
    MvPolynomial (m × m ⊕ n × n) ℤ →+*
      AlgebraicClosure (FractionRing (MvPolynomial (m × m ⊕ n × n) ℤ)) :=
  (algebraMap (FractionRing (MvPolynomial (m × m ⊕ n × n) ℤ)) _).comp
    (algebraMap (MvPolynomial (m × m ⊕ n × n) ℤ) _)

private lemma univAlgClosureHom_injective (m n : Type*) :
    Function.Injective (univAlgClosureHom m n) :=
  (algebraMap (FractionRing (MvPolynomial (m × m ⊕ n × n) ℤ)) _).injective.comp
    (IsFractionRing.injective _ _)

private def univEvalHom {m n R : Type*} [CommRing R] (A : Matrix m m R) (B : Matrix n n R) :
    MvPolynomial (m × m ⊕ n × n) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim (fun p ↦ A p.1 p.2) (fun q ↦ B q.1 q.2))

private lemma map_univEvalHom_left {m n R : Type*} [CommRing R]
    (A : Matrix m m R) (B : Matrix n n R) : (univMatLeft m n).map (univEvalHom A B) = A := by
  ext i j; change univEvalHom A B (MvPolynomial.X (Sum.inl (i, j))) = A i j
  rw [univEvalHom, MvPolynomial.eval₂Hom_X']; rfl

private lemma map_univEvalHom_right {m n R : Type*} [CommRing R]
    (A : Matrix m m R) (B : Matrix n n R) : (univMatRight m n).map (univEvalHom A B) = B := by
  ext i j; change univEvalHom A B (MvPolynomial.X (Sum.inr (i, j))) = B i j
  rw [univEvalHom, MvPolynomial.eval₂Hom_X']; rfl

private lemma mapRingHom_resultant_charpoly_map_C {m S T : Type*} [Fintype m] [DecidableEq m]
    [CommRing S] [CommRing T] (φ : S →+* T) (A : Matrix m m S) (G : S[X][X]) (q : ℕ) :
    (Polynomial.mapRingHom φ) ((A.charpoly.map C).resultant G (Fintype.card m) q) =
      ((A.map φ).charpoly.map C).resultant (G.map (Polynomial.mapRingHom φ))
        (Fintype.card m) q := by
  rw [← resultant_map_map, map_mapRingHom_map_C, ← Matrix.charpoly_map]

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- **Universal determinant of a Kronecker difference.** Over any commutative ring `R`,
`det (A ⊗ₖ 1 - 1 ⊗ₖ B) = Res(χ_A, χ_B)` with degree bounds `|m|` and `|n|`. -/
theorem det_kronecker_sub_eq_resultant (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ (1 : Matrix n n R) - (1 : Matrix m m R) ⊗ₖ B).det =
      A.charpoly.resultant B.charpoly (Fintype.card m) (Fintype.card n) := by
  have hU : (univMatLeft m n ⊗ₖ 1 - 1 ⊗ₖ univMatRight m n).det =
      (univMatLeft m n).charpoly.resultant (univMatRight m n).charpoly
        (Fintype.card m) (Fintype.card n) :=
    univAlgClosureHom_injective m n <| by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, map_kronecker_sub_ringHom,
        det_kronecker_sub_eq_resultant_of_isAlgClosed, charpoly_map, charpoly_map,
        resultant_map_map]
  have h := congrArg (univEvalHom A B) hU
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, map_kronecker_sub_ringHom, ← resultant_map_map,
    ← Matrix.charpoly_map (univMatLeft m n), ← Matrix.charpoly_map (univMatRight m n),
    map_univEvalHom_left, map_univEvalHom_right] at h

/-- **Universal determinant of a Kronecker sum.** Over any commutative ring `R`,
`det (A.kroneckerSum B) = Res(χ_A, χ_{-B})` with degree bounds `|m|` and `|n|`. -/
theorem det_kroneckerSum_eq_resultant (A : Matrix m m R) (B : Matrix n n R) :
    (A.kroneckerSum B).det =
      A.charpoly.resultant ((-B).charpoly) (Fintype.card m) (Fintype.card n) := by
  have hsum : A.kroneckerSum B = A ⊗ₖ (1 : Matrix n n R) - (1 : Matrix m m R) ⊗ₖ (-B) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    by_cases hik : i = k <;> simp [kroneckerSum_apply, Matrix.one_apply, sub_eq_add_neg, hik]
  rw [hsum, det_kronecker_sub_eq_resultant]

/-- **Universal characteristic polynomial of a Kronecker sum.** Over any commutative ring `R`,
`χ_{A ⊞ B}(T) = Res_X(χ_A(X), χ_B(T - X))` with degree bounds `|m|` and `|n|`. -/
theorem charpoly_kroneckerSum_eq_resultant (A : Matrix m m R) (B : Matrix n n R) :
    (A.kroneckerSum B).charpoly =
      (A.charpoly.map C).resultant ((B.charpoly.map C).comp (C X - X))
        (Fintype.card m) (Fintype.card n) := by
  have hU : ((univMatLeft m n).kroneckerSum (univMatRight m n)).charpoly =
      ((univMatLeft m n).charpoly.map C).resultant
        (((univMatRight m n).charpoly.map C).comp (C X - X))
        (Fintype.card m) (Fintype.card n) :=
    Polynomial.map_injective (univAlgClosureHom m n) (univAlgClosureHom_injective m n) <| by
      rw [← Matrix.charpoly_map, map_kroneckerSum_ringHom, ← coe_mapRingHom,
        mapRingHom_resultant_charpoly_map_C, map_comp_map_C, Polynomial.map_sub, map_C,
        Polynomial.map_X, coe_mapRingHom, Polynomial.map_X,
        ← Matrix.charpoly_map (univMatRight m n), charpoly_kroneckerSum_eq_resultant_of_isAlgClosed]
  have h := congrArg (Polynomial.mapRingHom (univEvalHom A B)) hU
  rwa [coe_mapRingHom, ← Matrix.charpoly_map ((univMatLeft m n).kroneckerSum _),
    map_kroneckerSum_ringHom, ← coe_mapRingHom, mapRingHom_resultant_charpoly_map_C,
    map_comp_map_C, Polynomial.map_sub, map_C, Polynomial.map_X, coe_mapRingHom, Polynomial.map_X,
    ← Matrix.charpoly_map (univMatRight m n),
    map_univEvalHom_left, map_univEvalHom_right] at h

/-- **Universal characteristic polynomial of a Kronecker difference.** Over any commutative ring
`R`, `χ_{A ⊗ₖ 1 - 1 ⊗ₖ B}(T) = (-1) ^ (|m| * |n|) * Res_X(χ_A(X), χ_B(X - T))` with degree bounds
`|m|` and `|n|`. -/
theorem charpoly_kronecker_sub_eq_resultant (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ (1 : Matrix n n R) - (1 : Matrix m m R) ⊗ₖ B).charpoly =
      (-1) ^ (Fintype.card m * Fintype.card n) *
        (A.charpoly.map C).resultant ((B.charpoly.map C).comp (X - C X))
          (Fintype.card m) (Fintype.card n) := by
  have hU : (univMatLeft m n ⊗ₖ 1 - 1 ⊗ₖ univMatRight m n).charpoly =
      (-1) ^ (Fintype.card m * Fintype.card n) *
        ((univMatLeft m n).charpoly.map C).resultant
          (((univMatRight m n).charpoly.map C).comp (X - C X))
          (Fintype.card m) (Fintype.card n) :=
    Polynomial.map_injective (univAlgClosureHom m n) (univAlgClosureHom_injective m n) <| by
      rw [← Matrix.charpoly_map, map_kronecker_sub_ringHom, ← coe_mapRingHom, map_mul, map_pow,
        map_neg, map_one, mapRingHom_resultant_charpoly_map_C, map_comp_map_C, Polynomial.map_sub,
        Polynomial.map_X, map_C, coe_mapRingHom, Polynomial.map_X,
        ← Matrix.charpoly_map (univMatRight m n),
        charpoly_kronecker_sub_eq_resultant_of_isAlgClosed]
  have h := congrArg (Polynomial.mapRingHom (univEvalHom A B)) hU
  rwa [coe_mapRingHom, ← Matrix.charpoly_map (univMatLeft m n ⊗ₖ 1 - _),
    map_kronecker_sub_ringHom, ← coe_mapRingHom, map_mul, map_pow, map_neg, map_one,
    mapRingHom_resultant_charpoly_map_C, map_comp_map_C, Polynomial.map_sub, Polynomial.map_X,
    map_C, coe_mapRingHom, Polynomial.map_X,
    ← Matrix.charpoly_map (univMatRight m n), map_univEvalHom_left, map_univEvalHom_right] at h

/-- **Universal characteristic polynomial of a Kronecker product.** Over any commutative ring `R`,
`(A ⊗ₖ B).charpoly` is the resultant of `A.charpoly.map C` and
`Polynomial.homogenizeRev (Fintype.card n) B.charpolyRev` with degree bounds `|m|` and `|n|`. -/
theorem charpoly_kronecker_eq_resultant (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ B).charpoly =
      (A.charpoly.map C).resultant (homogenizeRev (Fintype.card n) B.charpolyRev)
        (Fintype.card m) (Fintype.card n) := by
  have hU : (univMatLeft m n ⊗ₖ univMatRight m n).charpoly =
      ((univMatLeft m n).charpoly.map C).resultant
        (homogenizeRev (Fintype.card n) (univMatRight m n).charpolyRev)
        (Fintype.card m) (Fintype.card n) :=
    Polynomial.map_injective (univAlgClosureHom m n) (univAlgClosureHom_injective m n) <| by
      rw [← Matrix.charpoly_map, map_kronecker_ringHom, ← coe_mapRingHom,
        mapRingHom_resultant_charpoly_map_C, map_homogenizeRev, ← charpolyRev_map,
        charpoly_kronecker_eq_resultant_of_isAlgClosed]
  have h := congrArg (Polynomial.mapRingHom (univEvalHom A B)) hU
  rwa [coe_mapRingHom, ← Matrix.charpoly_map (univMatLeft m n ⊗ₖ _), map_kronecker_ringHom,
    ← coe_mapRingHom, mapRingHom_resultant_charpoly_map_C, map_homogenizeRev, ← charpolyRev_map,
    map_univEvalHom_left, map_univEvalHom_right] at h

/-- **Universal reversed characteristic polynomial of a Kronecker product.** Over any commutative
ring `R`, `det (1 - T (A ⊗ₖ B)) = Res_X(χ_A(X), P_B(T X))` with degree bounds `|m|` and `|n|`. -/
theorem charpolyRev_kronecker_eq_resultant (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ B).charpolyRev =
      (A.charpoly.map C).resultant ((B.charpolyRev.map C).comp (C X * X))
        (Fintype.card m) (Fintype.card n) := by
  have hU : (univMatLeft m n ⊗ₖ univMatRight m n).charpolyRev =
      ((univMatLeft m n).charpoly.map C).resultant
        (((univMatRight m n).charpolyRev.map C).comp (C X * X))
        (Fintype.card m) (Fintype.card n) :=
    Polynomial.map_injective (univAlgClosureHom m n) (univAlgClosureHom_injective m n) <| by
      rw [← charpolyRev_map, map_kronecker_ringHom, ← coe_mapRingHom,
        mapRingHom_resultant_charpoly_map_C, map_comp_map_C, Polynomial.map_mul, map_C,
        Polynomial.map_X, coe_mapRingHom, Polynomial.map_X, ← charpolyRev_map,
        charpolyRev_kronecker_eq_resultant_of_isAlgClosed]
  have h := congrArg (Polynomial.mapRingHom (univEvalHom A B)) hU
  rwa [coe_mapRingHom, ← charpolyRev_map, map_kronecker_ringHom, ← coe_mapRingHom,
    mapRingHom_resultant_charpoly_map_C, map_comp_map_C, Polynomial.map_mul, map_C,
    Polynomial.map_X, coe_mapRingHom, Polynomial.map_X, ← charpolyRev_map,
    map_univEvalHom_left, map_univEvalHom_right] at h

end UniversalResultant

section SpectralInvariance
variable {m₁ m₂ n₁ n₂ R : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [CommRing R]

/-- **Spectral invariance of Kronecker products.** Over any commutative ring `R`,
`(A ⊗ₖ B).charpoly` depends on `(A, B)` only through `|m|`, `|n|`, `A.charpoly`, and `B.charpoly`.
-/
theorem charpoly_kronecker_eq_of_charpoly_eq {A₁ : Matrix m₁ m₁ R} {A₂ : Matrix m₂ m₂ R}
    {B₁ : Matrix n₁ n₁ R} {B₂ : Matrix n₂ n₂ R}
    (hm : Fintype.card m₁ = Fintype.card m₂) (hn : Fintype.card n₁ = Fintype.card n₂)
    (hA : A₁.charpoly = A₂.charpoly) (hB : B₁.charpoly = B₂.charpoly) :
    (A₁ ⊗ₖ B₁).charpoly = (A₂ ⊗ₖ B₂).charpoly := by
  have hBrev : B₁.charpolyRev = B₂.charpolyRev := (charpolyRev_eq_charpolyRev_iff hn).2 hB
  rw [charpoly_kronecker_eq_resultant, charpoly_kronecker_eq_resultant, hm, hn, hA, hBrev]

/-- **Spectral invariance of Kronecker sums.** Over any commutative ring `R`,
`(A.kroneckerSum B).charpoly` depends on `(A, B)` only through `|m|`, `|n|`, `A.charpoly`, and
`B.charpoly`. -/
theorem charpoly_kroneckerSum_eq_of_charpoly_eq {A₁ : Matrix m₁ m₁ R} {A₂ : Matrix m₂ m₂ R}
    {B₁ : Matrix n₁ n₁ R} {B₂ : Matrix n₂ n₂ R}
    (hm : Fintype.card m₁ = Fintype.card m₂) (hn : Fintype.card n₁ = Fintype.card n₂)
    (hA : A₁.charpoly = A₂.charpoly) (hB : B₁.charpoly = B₂.charpoly) :
    (A₁.kroneckerSum B₁).charpoly = (A₂.kroneckerSum B₂).charpoly := by
  rw [charpoly_kroneckerSum_eq_resultant, charpoly_kroneckerSum_eq_resultant, hm, hn, hA, hB]

/-- **Spectral invariance of Kronecker differences.** Over any commutative ring `R`,
`(A ⊗ₖ 1 - 1 ⊗ₖ B).charpoly` depends on `(A, B)` only through `|m|`, `|n|`, `A.charpoly`, and
`B.charpoly`. -/
theorem charpoly_kronecker_sub_eq_of_charpoly_eq {A₁ : Matrix m₁ m₁ R} {A₂ : Matrix m₂ m₂ R}
    {B₁ : Matrix n₁ n₁ R} {B₂ : Matrix n₂ n₂ R}
    (hm : Fintype.card m₁ = Fintype.card m₂) (hn : Fintype.card n₁ = Fintype.card n₂)
    (hA : A₁.charpoly = A₂.charpoly) (hB : B₁.charpoly = B₂.charpoly) :
    (A₁ ⊗ₖ (1 : Matrix n₁ n₁ R) - (1 : Matrix m₁ m₁ R) ⊗ₖ B₁).charpoly =
      (A₂ ⊗ₖ (1 : Matrix n₂ n₂ R) - (1 : Matrix m₂ m₂ R) ⊗ₖ B₂).charpoly := by
  rw [charpoly_kronecker_sub_eq_resultant, charpoly_kronecker_sub_eq_resultant, hm, hn, hA, hB]

end SpectralInvariance

end Matrix
