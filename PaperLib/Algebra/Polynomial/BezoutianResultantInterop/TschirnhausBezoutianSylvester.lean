/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.Bezoutian
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.Polynomial.PrescribedPowerSums
public import TauCeti.RingTheory.Polynomial.Tschirnhaus

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Interoperability of Tschirnhaus Transforms, Bézoutian Matrices, and Sylvester Resultants

This module establishes the characteristic-free determinant identity between univariate Bézoutian
matrices and Sylvester resultants over arbitrary commutative rings, derives the Bézoutian nullity
and algebraically closed common-root characterization, and bridges
`Polynomial.tschirnhausPolynomial` with bivariate resultant projection, Bézoutian determinants,
Newton power-sum polynomials, and separability criteria under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Bézoutian determinant and Sylvester resultant identity
   (`PaperLib.Algebra.Polynomial.bezoutianMatrix_det_eq_resultant_upToSign`)**:
   Over any commutative ring `R`, for `f g : R[X]` with `f.natDegree ≤ n` and
   `g.natDegree ≤ n`,
   `(Polynomial.bezoutianMatrix n f g).det = (-1 : R) ^ (n * (n - 1) / 2) * f.resultant g n n`.
   When `f.natDegree = n`, this specializes to
   `(-1 : R) ^ (n * (n - 1) / 2) * f.leadingCoeff ^ (n - g.natDegree) * f.resultant g`, and for
   monic `f` of degree `n` to `(-1 : R) ^ (n * (n - 1) / 2) * f.resultant g`. The proof pairs
   the column-multiplication relation over `AdjoinRoot f` with `AdjoinRoot.norm_mk_eq_resultant`
   and `Fin.sign_revPerm` in the monic case, then extends to arbitrary rings and leading
   coefficients via universal polynomial specialization in `FractionRing (MvPolynomial _ ℤ)`.
2. **Bézoutian nullity and common-root characterization
   (`PaperLib.Algebra.Polynomial.bezoutian_nullity_eq_gcd_natDegree`)**:
   Over any field `K`, rank-nullity on `Polynomial.rank_bezoutianMatrix` yields
   `Module.finrank K (LinearMap.ker (Polynomial.bezoutianMatrix n f g).mulVecLin) =
   n - max f.natDegree g.natDegree + (EuclideanDomain.gcd f g).natDegree`, reducing to
   `(EuclideanDomain.gcd f g).natDegree` when `max f.natDegree g.natDegree = n`. Over an
   algebraically closed field `K` with `0 < n` and `max f.natDegree g.natDegree = n`, vanishing of
   the Bézoutian determinant, vanishing of `f.resultant g n n`, positive Bézoutian nullity, and
   existence of a common root in `K` are all equivalent.
3. **Tschirnhaus elimination, Bézoutian, Newton power-sum, and separability bridges
   (`PaperLib.Algebra.Polynomial.tschirnhausPolynomial_eq_resultantElimination`)**:
   Evaluates `Polynomial.tschirnhausPolynomial f T` at `y : R` as
   `f.resultant (C y - T) f.natDegree T.natDegree` and via `Polynomial.Bivariate.swap`,
   characterizes its roots over algebraically closed fields as `{T α | f α = 0}`, identifies it
   up to the signed Bézoutian determinant of `(f.map C, C X - T.map C)`, equates it with
   `TauCeti.newtonPolynomial` of the root power sums `∑ α, (T α) ^ k` in characteristic zero,
   and characterizes `Polynomial.Separable f ∧ Polynomial.TschirnhausAdmissible f T` via
   nonvanishing of
   `(Polynomial.bezoutianMatrix f.natDegree (tschirnhausPolynomial f T) _).det`.
4. **Hypothesis-sharpness counterexamples**:
   Sharpness theorems demonstrating necessity of degree bounds, positive dimension, nonzero
   polynomial hypothesis, and algebraic closure, together with concrete sanity checks over `ℚ`,
   `ℂ`, and `ZMod 2`.

## Main results

* `PaperLib.Algebra.Polynomial.det_bezoutianMatrix_one_right`,
  `PaperLib.Algebra.Polynomial.bezoutianMatrix_det_eq_resultant_upToSign_monic`,
  `PaperLib.Algebra.Polynomial.bezoutianMatrix_det_eq_resultant_upToSign`,
  `PaperLib.Algebra.Polynomial.bezoutianMatrix_det_eq_sylvester_det_upToSign`,
  `PaperLib.Algebra.Polynomial.bezoutianMatrix_det_eq_leadingCoeff_pow_mul_resultant`,
  `PaperLib.Algebra.Polynomial.resultant_eq_bezoutianMatrix_det_upToSign`,
  `PaperLib.Algebra.Polynomial.resultant_eq_zero_iff_det_bezoutianMatrix_eq_zero`.
* `PaperLib.Algebra.Polynomial.bezoutian_nullity_eq_gcd_natDegree`,
  `PaperLib.Algebra.Polynomial.bezoutian_nullity_eq_gcd_natDegree_of_max_eq`,
  `PaperLib.Algebra.Polynomial.det_bezoutianMatrix_eq_zero_iff_exists_common_root`,
  `PaperLib.Algebra.Polynomial.resultant_eq_zero_iff_exists_common_root`,
  `PaperLib.Algebra.Polynomial.exists_common_root_iff_one_le_bezoutian_nullity`.
* `PaperLib.Algebra.Polynomial.tschirnhausPolynomial_eq_resultantElimination`,
  `PaperLib.Algebra.Polynomial.eval_tschirnhausPolynomial_eq_resultant`,
  `PaperLib.Algebra.Polynomial.eval_bivariate_resultant_tschirnhaus`,
  `PaperLib.Algebra.Polynomial.eval_tschirnhausPolynomial_eq_resultant_natDegree`,
  `PaperLib.Algebra.Polynomial.eval_tschirnhausPolynomial_eq_zero_iff_exists_root`,
  `PaperLib.Algebra.Polynomial.det_bezoutianMatrix_tschirnhaus_eq_upToSign`,
  `PaperLib.Algebra.Polynomial.det_bezoutianMatrix_tschirnhaus_eq_monic`,
  `PaperLib.Algebra.Polynomial.tschirnhausPolynomial_eq_bezoutianMatrix_det_monic`,
  `PaperLib.Algebra.Polynomial.det_bezoutianMatrix_eval_tschirnhaus`,
  `PaperLib.Algebra.Polynomial.tschirnhausPolynomial_eq_newtonPolynomial_powerSums`,
  `PaperLib.Algebra.Polynomial.natDegree_tschirnhausPolynomial_field`,
  `PaperLib.Algebra.Polynomial.det_bezoutianMatrix_tschirnhaus_deriv_ne_zero_iff`,
  `PaperLib.Algebra.Polynomial.tschirnhausAdmissible_iff_det_bezoutianMatrix_deriv_ne_zero`,
  `PaperLib.Algebra.Polynomial.tschirnhausAdmissible_iff_discr_ne_zero`.
* `PaperLib.Algebra.Polynomial.bezoutianMatrix_det_degree_bound_sharpness`,
  `PaperLib.Algebra.Polynomial.det_bezoutianMatrix_zero_dim_sharpness`,
  `PaperLib.Algebra.Polynomial.eval_tschirnhausPolynomial_zero_poly_sharpness`,
  `PaperLib.Algebra.Polynomial.det_bezoutianMatrix_not_isAlgClosed_sharpness`.

## References

* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Graduate
  Texts in Mathematics 138, Springer-Verlag, Berlin, Sections 3.3.2 and 6.3,
  doi:10.1007/978-3-662-02945-9.
* [D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*][coxlittleoshea1997]
  (1997), 2nd ed., Undergraduate Texts in Mathematics, Springer, Ch. 3, Sections 5--6,
  ISBN 978-0-387-94680-1.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. IV, Section 8, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.
-/

public section

open Polynomial
open scoped Matrix Polynomial.Bivariate

namespace PaperLib.Algebra.Polynomial

/-! ### 1. Bézoutian Determinant and Sylvester Resultant Identity -/

section BezoutianResultantIdentity

private lemma neg_one_pow_mul_self {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

private lemma bezoutianCoeff_one_right {R : Type*} [CommRing R] (f : R[X]) (i j : ℕ) :
    Polynomial.bezoutianCoeff f 1 i j = f.coeff (i + j + 1) := by
  rw [Polynomial.bezoutianCoeff_def, Finset.sum_eq_single 0]
  · simp [coeff_one]
  · intro r hr hr0
    rw [Finset.mem_range] at hr
    simp [coeff_one, hr0, show i + j + 1 - r ≠ 0 by omega]
  · simp

/-- Determinant of the `f.natDegree × f.natDegree` Bézoutian matrix of a monic polynomial `f`
with `1` over any commutative ring `R`:
`(Polynomial.bezoutianMatrix f.natDegree f 1).det =
  (-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2)`. -/
theorem det_bezoutianMatrix_one_right {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) :
    (Polynomial.bezoutianMatrix f.natDegree f 1).det =
      (-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2) := by
  set n := f.natDegree
  let A : Matrix (Fin n) (Fin n) R := Polynomial.bezoutianMatrix n f 1
  let B : Matrix (Fin n) (Fin n) R := A.submatrix id Fin.revPerm
  have hB_entry : ∀ i j : Fin n, B i j = f.coeff ((i : ℕ) + (j.rev : ℕ) + 1) := fun i j ↦ by
    simp [B, A, bezoutianCoeff_one_right]
  have htri : B.IsUpperTriangular := fun i j hij ↦ by
    have hij' : (j : ℕ) < (i : ℕ) := hij
    rw [hB_entry, coeff_eq_zero_of_natDegree_lt (by rw [Fin.val_rev]; omega)]
  have hdetB : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [hB_entry, show (i : ℕ) + (i.rev : ℕ) + 1 = f.natDegree by rw [Fin.val_rev]; omega,
      coeff_natDegree, hf.leadingCoeff]
  have hperm : B.det = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : R) * A.det :=
    Matrix.det_permute' Fin.revPerm A
  have hsign : (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : R) =
      (-1 : R) ^ (n * (n - 1) / 2) := by
    rw [Fin.sign_revPerm, Nat.choose_two_right]
    simp
  rw [hdetB, hsign] at hperm
  calc
    A.det = (-1 : R) ^ (n * (n - 1) / 2) * ((-1 : R) ^ (n * (n - 1) / 2) * A.det) := by
      rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
    _ = (-1 : R) ^ (n * (n - 1) / 2) := by rw [← hperm, mul_one]

private theorem bezoutian_adjoinRoot_mul_eq {R : Type*} [CommRing R] {f g : R[X]}
    (hg : g.natDegree ≤ f.natDegree) :
    (X - C (AdjoinRoot.root f)) * (∑ a : Fin f.natDegree, C (∑ b : Fin f.natDegree,
        Polynomial.bezoutianMatrix f.natDegree f g b a • AdjoinRoot.root f ^ (b : ℕ)) *
        X ^ (a : ℕ)) =
      f.map (AdjoinRoot.of f) * C (AdjoinRoot.mk f g) := by
  let φ : R →+* (AdjoinRoot f)[X] := C.comp (AdjoinRoot.of f)
  have hid := Polynomial.sum_bezoutianMatrix_mul_pow_mul_sub
    (natDegree_map_le : (f.map φ).natDegree ≤ f.natDegree)
    (natDegree_map_le.trans hg : (g.map φ).natDegree ≤ f.natDegree) X (C (AdjoinRoot.root f))
  have heval : ∀ p : R[X], (p.map φ).eval (C (AdjoinRoot.root f)) = C (AdjoinRoot.mk f p) :=
    fun p ↦ by
      rw [eval_map, show eval₂ φ (C (AdjoinRoot.root f)) p =
          C (eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) p) by
        simpa [φ] using (hom_eval₂ p (AdjoinRoot.of f) C (AdjoinRoot.root f)).symm,
        ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]
  have hlhs : (∑ a : Fin f.natDegree, ∑ b : Fin f.natDegree,
        Polynomial.bezoutianMatrix f.natDegree (f.map φ) (g.map φ) a b * X ^ (a : ℕ) *
          C (AdjoinRoot.root f) ^ (b : ℕ)) =
      ∑ a : Fin f.natDegree, C (∑ b : Fin f.natDegree,
        Polynomial.bezoutianMatrix f.natDegree f g b a • AdjoinRoot.root f ^ (b : ℕ)) *
          X ^ (a : ℕ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hm := congrFun (congrFun (Polynomial.bezoutianMatrix_map φ f.natDegree f g) a) b
    simp only [Matrix.map_apply, φ, RingHom.comp_apply, Polynomial.bezoutianMatrix_apply] at hm
    rw [Polynomial.bezoutianMatrix_apply, Polynomial.bezoutianMatrix_apply, ← hm,
      Polynomial.bezoutianCoeff_comm, ← map_pow, mul_right_comm _ (X ^ (a : ℕ)), ← map_mul,
      Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  rw [hlhs, show (f.map φ).eval X = f.map (AdjoinRoot.of f) by
      simp [φ, ← Polynomial.map_map, eval_map, eval₂_C_X],
    heval f, heval g, AdjoinRoot.mk_self, C_0, mul_zero, sub_zero] at hid
  exact hid

private theorem bezoutian_adjoinRoot_col_eq {R : Type*} [CommRing R] {f g : R[X]}
    (hg : g.natDegree ≤ f.natDegree) (i : Fin f.natDegree) :
    (∑ b : Fin f.natDegree,
        Polynomial.bezoutianMatrix f.natDegree f g b i • AdjoinRoot.root f ^ (b : ℕ)) =
      AdjoinRoot.mk f g * ∑ b : Fin f.natDegree,
        Polynomial.bezoutianMatrix f.natDegree f 1 b i • AdjoinRoot.root f ^ (b : ℕ) := by
  have hg_eq := bezoutian_adjoinRoot_mul_eq (f := f) hg
  have h1_eq := bezoutian_adjoinRoot_mul_eq (f := f) (g := 1) (by simp)
  rw [map_one, C_1, mul_one] at h1_eq
  rw [← h1_eq, mul_assoc, Finset.sum_mul] at hg_eq
  simp_rw [mul_right_comm _ (X ^ _), ← C_mul, mul_comm _ (AdjoinRoot.mk f g)] at hg_eq
  have hcoeff := congrArg (fun p : (AdjoinRoot f)[X] ↦ p.coeff (i : ℕ))
    ((monic_X_sub_C (AdjoinRoot.root f)).isRegular.left hg_eq)
  simpa only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hcoeff

private theorem bezoutianMatrix_det_eq_resultant_upToSign_monic_aux {R : Type*} [CommRing R]
    {f g : R[X]} (hf : f.Monic) (hg : g.natDegree ≤ f.natDegree) :
    (Polynomial.bezoutianMatrix f.natDegree f g).det =
      (-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2) *
        f.resultant g f.natDegree f.natDegree := by
  let B := Polynomial.bezoutianMatrix f.natDegree f g
  let B₁ := Polynomial.bezoutianMatrix f.natDegree f 1
  let e₂ : (Fin f.natDegree → R) ≃ₗ[R] AdjoinRoot f :=
    (AdjoinRoot.powerBasisAux' hf).equivFun.symm
  let M : AdjoinRoot f →ₗ[R] AdjoinRoot f := Algebra.lmul R (AdjoinRoot f) (AdjoinRoot.mk f g)
  have he₂_mulVec : ∀ (h : R[X]) (v : Fin f.natDegree → R),
      e₂ (Polynomial.bezoutianMatrix f.natDegree f h *ᵥ v) = ∑ i : Fin f.natDegree, v i •
        ∑ b : Fin f.natDegree,
          Polynomial.bezoutianMatrix f.natDegree f h b i • AdjoinRoot.root f ^ (b : ℕ) :=
    fun h v ↦ by
      have he : e₂ (Polynomial.bezoutianMatrix f.natDegree f h *ᵥ v) = ∑ b : Fin f.natDegree,
          (Polynomial.bezoutianMatrix f.natDegree f h *ᵥ v) b • AdjoinRoot.root f ^ (b : ℕ) := by
        dsimp only [e₂]
        rw [Module.Basis.equivFun_symm_apply]
        exact Finset.sum_congr rfl fun b _ ↦
          congrArg (_ • ·) ((AdjoinRoot.powerBasis' hf).basis_eq_pow b)
      rw [he, show (∑ b : Fin f.natDegree,
            (Polynomial.bezoutianMatrix f.natDegree f h *ᵥ v) b • AdjoinRoot.root f ^ (b : ℕ)) =
          ∑ b : Fin f.natDegree, ∑ i : Fin f.natDegree, v i •
            (Polynomial.bezoutianMatrix f.natDegree f h b i • AdjoinRoot.root f ^ (b : ℕ)) from
        Finset.sum_congr rfl fun b _ ↦ by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm _ (v i), mul_smul],
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.smul_sum).symm
  have hcomm :
      e₂.toLinearMap ∘ₗ B.mulVecLin ∘ₗ e₂.symm.toLinearMap =
        M ∘ₗ (e₂.toLinearMap ∘ₗ B₁.mulVecLin ∘ₗ e₂.symm.toLinearMap) := by
    ext x
    obtain ⟨v, rfl⟩ := e₂.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Matrix.mulVecLin_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', M, B, B₁]
    rw [he₂_mulVec g v, he₂_mulVec 1 v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [bezoutian_adjoinRoot_col_eq hg i, mul_smul_comm]
  have hdet := congrArg LinearMap.det hcomm
  have hL : LinearMap.det (e₂.toLinearMap ∘ₗ B.mulVecLin ∘ₗ e₂.symm.toLinearMap) = B.det := by
    rw [LinearMap.det_conj B.mulVecLin e₂, ← Matrix.toLin'_apply', LinearMap.det_toLin']
  have hL₁ : LinearMap.det (e₂.toLinearMap ∘ₗ B₁.mulVecLin ∘ₗ e₂.symm.toLinearMap) = B₁.det := by
    rw [LinearMap.det_conj B₁.mulVecLin e₂, ← Matrix.toLin'_apply', LinearMap.det_toLin']
  have hM : LinearMap.det M = f.resultant g f.natDegree f.natDegree := by
    change LinearMap.det (Algebra.lmul R (AdjoinRoot f) (AdjoinRoot.mk f g)) = _
    rw [← Algebra.norm_apply, AdjoinRoot.norm_mk_eq_resultant_of_natDegree_le hf hg]
  rw [hL, LinearMap.det_comp, hL₁, hM, det_bezoutianMatrix_one_right hf] at hdet
  rw [hdet, mul_comm]

/-- For a monic polynomial `f : R[X]` of degree `n` and `g : R[X]` with `g.natDegree ≤ n` over
any commutative ring `R`,
`(Polynomial.bezoutianMatrix n f g).det = (-1 : R) ^ (n * (n - 1) / 2) * f.resultant g`. -/
theorem bezoutianMatrix_det_eq_resultant_upToSign_monic {R : Type*} [CommRing R] {n : ℕ}
    {f g : R[X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hg : g.natDegree ≤ n) :
    (Polynomial.bezoutianMatrix n f g).det = (-1 : R) ^ (n * (n - 1) / 2) * f.resultant g := by
  subst hdeg
  rw [bezoutianMatrix_det_eq_resultant_upToSign_monic_aux hf hg, hf.resultant_of_le hg]

private lemma map_genericPoly_eq {R : Type*} [CommRing R] (n : ℕ) (b : Bool)
    (φ : MvPolynomial (Fin (n + 1) × Bool) ℤ →+* R) (p : R[X]) (hp : p.natDegree ≤ n)
    (hcoeff : ∀ i : Fin (n + 1), φ (MvPolynomial.X (i, b)) = p.coeff (i : ℕ)) :
    (∑ i : Fin (n + 1), C (MvPolynomial.X (i, b)) * X ^ (i : ℕ)).map φ = p := by
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, hcoeff]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ C (p.coeff i) * X ^ i) (n + 1)]
  simpa only [C_mul_X_pow_eq_monomial] using
    (as_sum_range' p (n + 1) (Nat.lt_succ_of_le hp)).symm

/-- **Characteristic-Free Bézoutian--Sylvester Determinant Identity.**
Over any commutative ring `R`, for `f g : R[X]` with `f.natDegree ≤ n` and `g.natDegree ≤ n`,
`(Polynomial.bezoutianMatrix n f g).det = (-1 : R) ^ (n * (n - 1) / 2) * f.resultant g n n`. -/
theorem bezoutianMatrix_det_eq_resultant_upToSign {R : Type*} [CommRing R] {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    (Polynomial.bezoutianMatrix n f g).det =
      (-1 : R) ^ (n * (n - 1) / 2) * f.resultant g n n := by
  classical
  -- Step 1: Build universal polynomials `F, G` of degree at most `n` over `ℤ[a₀..aₙ, b₀..bₙ]`.
  let S := MvPolynomial (Fin (n + 1) × Bool) ℤ
  let F : S[X] := ∑ i : Fin (n + 1), C (MvPolynomial.X (i, false)) * X ^ (i : ℕ)
  let G : S[X] := ∑ j : Fin (n + 1), C (MvPolynomial.X (j, true)) * X ^ (j : ℕ)
  have hF_deg : F.natDegree ≤ n :=
    (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ (natDegree_C_mul_X_pow_le _ _).trans
      (by omega))
  have hG_deg : G.natDegree ≤ n :=
    (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ (natDegree_C_mul_X_pow_le _ _).trans
      (by omega))
  -- Step 2: Normalize `F` to a monic polynomial `F₁` over `K = FractionRing S`.
  let K := FractionRing S
  let ι : S →+* K := algebraMap S K
  have hι : Function.Injective ι := IsFractionRing.injective S K
  let cS : S := MvPolynomial.X (Fin.last n, false)
  have hcS : cS ≠ 0 := MvPolynomial.X_ne_zero _
  have hcK : ι cS ≠ 0 := fun h ↦ hcS (hι (h.trans (map_zero ι).symm))
  have hF_coeff_n : F.coeff n = cS := by
    simp only [F, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [cS]
    · intro i _ hi
      have hne : n ≠ (i : ℕ) := fun h ↦ hi (Fin.ext (by simpa using h.symm))
      simp [hne]
    · simp
  let FK : K[X] := F.map ι
  let GK : K[X] := G.map ι
  let F₁ : K[X] := C (ι cS)⁻¹ * FK
  have hF₁_deg_le : F₁.natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hF_deg)
  have hF₁_coeff : F₁.coeff n = 1 := by
    rw [coeff_C_mul, coeff_map, hF_coeff_n, inv_mul_cancel₀ hcK]
  have hF₁_deg : F₁.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hF₁_deg_le (by rw [hF₁_coeff]; exact one_ne_zero)
  have hF₁_monic : F₁.Monic := by
    rw [Monic, leadingCoeff, hF₁_deg, hF₁_coeff]
  have hGK_deg : GK.natDegree ≤ n := natDegree_map_le.trans hG_deg
  -- Step 3: Deduce the universal identity over `K`, then clear denominators to `S`.
  have hmonic_id :=
    bezoutianMatrix_det_eq_resultant_upToSign_monic_aux hF₁_monic
      (show GK.natDegree ≤ F₁.natDegree by rw [hF₁_deg]; exact hGK_deg)
  rw [hF₁_deg] at hmonic_id
  have hFK_eq : FK = C (ι cS) * F₁ := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hcK, C_1, one_mul]
  have hdetK : (Polynomial.bezoutianMatrix n FK GK).det =
      (-1 : K) ^ (n * (n - 1) / 2) * FK.resultant GK n n := by
    calc
      (Polynomial.bezoutianMatrix n FK GK).det
        = (Polynomial.bezoutianMatrix n (C (ι cS) * F₁) GK).det := by rw [hFK_eq]
      _ = (ι cS) ^ n * (Polynomial.bezoutianMatrix n F₁ GK).det := by
          rw [Polynomial.bezoutianMatrix_C_mul_left, Matrix.det_smul, Fintype.card_fin]
      _ = (ι cS) ^ n * ((-1 : K) ^ (n * (n - 1) / 2) * F₁.resultant GK n n) := by
          rw [hmonic_id]
      _ = (-1 : K) ^ (n * (n - 1) / 2) * ((ι cS) ^ n * F₁.resultant GK n n) := by ring
      _ = (-1 : K) ^ (n * (n - 1) / 2) * FK.resultant GK n n := by
          rw [← Polynomial.resultant_C_mul_left F₁ GK n n (ι cS), ← hFK_eq]
  have hS_id : (Polynomial.bezoutianMatrix n F G).det =
      (-1 : S) ^ (n * (n - 1) / 2) * F.resultant G n n := by
    apply hι
    rw [Polynomial.det_bezoutianMatrix_map, map_mul, map_pow, map_neg, map_one,
      ← resultant_map_map F G n n ι]
    exact hdetK
  -- Step 4: Specialize along `S →+* R` sending `F ↦ f` and `G ↦ g`.
  let φ : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    fun p ↦ if p.2 then g.coeff (p.1 : ℕ) else f.coeff (p.1 : ℕ)
  have hF_map : F.map φ = f :=
    map_genericPoly_eq n false φ f hf fun i ↦ (MvPolynomial.eval₂Hom_X' _ _ (i, false)).trans rfl
  have hG_map : G.map φ = g :=
    map_genericPoly_eq n true φ g hg fun j ↦ (MvPolynomial.eval₂Hom_X' _ _ (j, true)).trans rfl
  have hR_id := congrArg φ hS_id
  rw [Polynomial.det_bezoutianMatrix_map, map_mul, map_pow, map_neg, map_one,
    ← resultant_map_map F G n n φ, hF_map, hG_map] at hR_id
  exact hR_id

/-- Direct Bézoutian--Sylvester matrix determinant identity over any commutative ring `R`:
`(Polynomial.bezoutianMatrix n f g).det = (-1 : R) ^ (n * (n - 1) / 2) * (f.sylvester g n n).det`.
-/
theorem bezoutianMatrix_det_eq_sylvester_det_upToSign {R : Type*} [CommRing R] {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    (Polynomial.bezoutianMatrix n f g).det =
      (-1 : R) ^ (n * (n - 1) / 2) * (f.sylvester g n n).det :=
  bezoutianMatrix_det_eq_resultant_upToSign hf hg

/-- Degree-`n` specialization of `bezoutianMatrix_det_eq_resultant_upToSign` for an arbitrary
polynomial `f` with `f.natDegree = n` and `g.natDegree ≤ n`:
`(Polynomial.bezoutianMatrix n f g).det =
  (-1 : R) ^ (n * (n - 1) / 2) * f.leadingCoeff ^ (n - g.natDegree) * f.resultant g`. -/
theorem bezoutianMatrix_det_eq_leadingCoeff_pow_mul_resultant {R : Type*} [CommRing R] {n : ℕ}
    {f g : R[X]} (hf : f.natDegree = n) (hg : g.natDegree ≤ n) :
    (Polynomial.bezoutianMatrix n f g).det =
      (-1 : R) ^ (n * (n - 1) / 2) * f.leadingCoeff ^ (n - g.natDegree) * f.resultant g := by
  rw [bezoutianMatrix_det_eq_resultant_upToSign hf.le hg]
  have hres : f.resultant g n n = f.leadingCoeff ^ (n - g.natDegree) * f.resultant g := by
    have hadd := resultant_add_right_deg f g f.natDegree g.natDegree (n - g.natDegree) le_rfl
    rw [Nat.add_sub_cancel' hg, hf] at hadd
    simpa [leadingCoeff, hf] using hadd
  rw [hres, mul_assoc]

/-- Inverted form of `bezoutianMatrix_det_eq_resultant_upToSign`:
`f.resultant g n n = (-1 : R) ^ (n * (n - 1) / 2) * (Polynomial.bezoutianMatrix n f g).det`. -/
theorem resultant_eq_bezoutianMatrix_det_upToSign {R : Type*} [CommRing R] {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    f.resultant g n n =
      (-1 : R) ^ (n * (n - 1) / 2) * (Polynomial.bezoutianMatrix n f g).det := by
  rw [bezoutianMatrix_det_eq_resultant_upToSign hf hg, ← mul_assoc, neg_one_pow_mul_self, one_mul]

/-- Over any commutative ring `R`, `f.resultant g n n = 0` if and only if
`(Polynomial.bezoutianMatrix n f g).det = 0`, assuming `f.natDegree ≤ n` and `g.natDegree ≤ n`. -/
theorem resultant_eq_zero_iff_det_bezoutianMatrix_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {f g : R[X]} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    f.resultant g n n = 0 ↔ (Polynomial.bezoutianMatrix n f g).det = 0 := by
  constructor
  · intro h
    rw [bezoutianMatrix_det_eq_resultant_upToSign hf hg, h, mul_zero]
  · intro h
    rw [resultant_eq_bezoutianMatrix_det_upToSign hf hg, h, mul_zero]

end BezoutianResultantIdentity

/-! ### 2. Bézoutian Nullity and Common-Root Characterization -/

section BezoutianNullityAndRoots

private lemma natDegree_gcd_le_max {K : Type*} [Field K] [DecidableEq K] (f g : K[X]) :
    (EuclideanDomain.gcd f g).natDegree ≤ max f.natDegree g.natDegree := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rcases eq_or_ne g 0 with rfl | hg0
    · simp
    · exact (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right 0 g) hg0).trans (le_max_right _ _)
  · exact (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left f g) hf0).trans (le_max_left _ _)

/-- **Bézoutian Nullity Formula.**
Over any field `K`, for polynomials `f, g : K[X]` with `f.natDegree ≤ n` and `g.natDegree ≤ n`,
the nullity of `Polynomial.bezoutianMatrix n f g` equals
`n - max f.natDegree g.natDegree + (EuclideanDomain.gcd f g).natDegree`. -/
theorem bezoutian_nullity_eq_gcd_natDegree {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    {f g : K[X]} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    Module.finrank K (LinearMap.ker (Polynomial.bezoutianMatrix n f g).mulVecLin) =
      n - max f.natDegree g.natDegree + (EuclideanDomain.gcd f g).natDegree := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Polynomial.bezoutianMatrix n f g).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  change (Polynomial.bezoutianMatrix n f g).rank +
      Module.finrank K (LinearMap.ker (Polynomial.bezoutianMatrix n f g).mulVecLin) = n at hrn
  rw [Polynomial.rank_bezoutianMatrix hf hg] at hrn
  have hgcd : (EuclideanDomain.gcd f g).natDegree ≤ max f.natDegree g.natDegree :=
    natDegree_gcd_le_max f g
  have hmax : max f.natDegree g.natDegree ≤ n := max_le hf hg
  omega

/-- Tight nullity specialization when `max f.natDegree g.natDegree = n`:
the nullity of `Polynomial.bezoutianMatrix n f g` equals `(EuclideanDomain.gcd f g).natDegree`. -/
theorem bezoutian_nullity_eq_gcd_natDegree_of_max_eq {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    {f g : K[X]} (hdeg : max f.natDegree g.natDegree = n) :
    Module.finrank K (LinearMap.ker (Polynomial.bezoutianMatrix n f g).mulVecLin) =
      (EuclideanDomain.gcd f g).natDegree := by
  rw [bezoutian_nullity_eq_gcd_natDegree (hdeg ▸ le_max_left _ _) (hdeg ▸ le_max_right _ _), hdeg,
    Nat.sub_self, zero_add]

private lemma ne_zero_or_ne_zero_of_max_natDegree_pos {K : Type*} [Field K] {n : ℕ} {f g : K[X]}
    (hn : 0 < n) (hdeg : max f.natDegree g.natDegree = n) : f ≠ 0 ∨ g ≠ 0 := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact Or.inr fun hg0 ↦ by subst hg0; simp at hdeg; omega
  · exact Or.inl hf0

private lemma not_isCoprime_iff_exists_eval_eq_zero {K : Type*} [Field K] [IsAlgClosed K]
    (f g : K[X]) :
    ¬ IsCoprime f g ↔ ∃ β : K, f.eval β = 0 ∧ g.eval β = 0 := by
  classical
  constructor
  · intro hnc
    by_cases hfg : f = 0 ∧ g = 0
    · exact ⟨0, by simp [hfg.1, hfg.2]⟩
    have hdeg : (EuclideanDomain.gcd f g).degree ≠ 0 := fun h0 ↦
      hnc (EuclideanDomain.gcd_isUnit_iff.mp (isUnit_iff_degree_eq_zero.mpr h0))
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root _ hdeg
    obtain ⟨qf, hqf⟩ := EuclideanDomain.gcd_dvd_left f g
    obtain ⟨qg, hqg⟩ := EuclideanDomain.gcd_dvd_right f g
    exact ⟨β, by rw [hqf, eval_mul, hβ, zero_mul], by rw [hqg, eval_mul, hβ, zero_mul]⟩
  · rintro ⟨β, hfβ, hgβ⟩ ⟨a, b, hab⟩
    have h1 := congrArg (Polynomial.eval β) hab
    simp only [eval_add, eval_mul, eval_one, hfβ, hgβ, mul_zero, add_zero] at h1
    exact zero_ne_one h1

/-- Over an algebraically closed field `K`, for `0 < n` and `max f.natDegree g.natDegree = n`,
`(Polynomial.bezoutianMatrix n f g).det = 0` if and only if `f` and `g` share a common root in `K`.
-/
theorem det_bezoutianMatrix_eq_zero_iff_exists_common_root {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {f g : K[X]} (hn : 0 < n) (hdeg : max f.natDegree g.natDegree = n) :
    (Polynomial.bezoutianMatrix n f g).det = 0 ↔ ∃ α : K, f.eval α = 0 ∧ g.eval α = 0 := by
  have hne := ne_zero_or_ne_zero_of_max_natDegree_pos hn hdeg
  have hcop := Polynomial.det_bezoutianMatrix_ne_zero_iff_isCoprime hne hdeg
  rw [← not_iff_not, not_not] at hcop
  exact hcop.trans (not_isCoprime_iff_exists_eval_eq_zero f g)

/-- Over an algebraically closed field `K`, for `0 < n` and `max f.natDegree g.natDegree = n`,
`f.resultant g n n = 0` if and only if `f` and `g` share a common root in `K`. -/
theorem resultant_eq_zero_iff_exists_common_root {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {f g : K[X]} (hn : 0 < n) (hdeg : max f.natDegree g.natDegree = n) :
    f.resultant g n n = 0 ↔ ∃ α : K, f.eval α = 0 ∧ g.eval α = 0 := by
  rw [resultant_eq_zero_iff_det_bezoutianMatrix_eq_zero
      (hdeg ▸ le_max_left _ _) (hdeg ▸ le_max_right _ _)]
  exact det_bezoutianMatrix_eq_zero_iff_exists_common_root hn hdeg

/-- Over an algebraically closed field `K`, for `0 < n` and `max f.natDegree g.natDegree = n`,
`f` and `g` share a common root in `K` if and only if the Bézoutian kernel has positive dimension.
-/
theorem exists_common_root_iff_one_le_bezoutian_nullity {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {f g : K[X]} (hn : 0 < n) (hdeg : max f.natDegree g.natDegree = n) :
    (∃ α : K, f.eval α = 0 ∧ g.eval α = 0) ↔
      1 ≤ Module.finrank K (LinearMap.ker (Polynomial.bezoutianMatrix n f g).mulVecLin) := by
  rw [← det_bezoutianMatrix_eq_zero_iff_exists_common_root hn hdeg,
    ← not_iff_not, not_le, Nat.lt_one_iff]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Polynomial.bezoutianMatrix n f g).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  change (Polynomial.bezoutianMatrix n f g).rank +
      Module.finrank K (LinearMap.ker (Polynomial.bezoutianMatrix n f g).mulVecLin) = n at hrn
  constructor
  · intro hdet
    have hu : IsUnit (Polynomial.bezoutianMatrix n f g) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hrank : (Polynomial.bezoutianMatrix n f g).rank = n := by
      simpa using Matrix.rank_of_isUnit _ hu
    omega
  · intro hker
    have hrank : (Polynomial.bezoutianMatrix n f g).rank = n := by omega
    have hsurj : Function.Surjective (Polynomial.bezoutianMatrix n f g).mulVecLin :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrank)
    have hinj : Function.Injective (Polynomial.bezoutianMatrix n f g).mulVecLin :=
      LinearMap.injective_iff_surjective.mpr hsurj
    intro hdet
    obtain ⟨v, hv0, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv0 (hinj (by simpa using hmv))

end BezoutianNullityAndRoots

/-! ### 3. Tschirnhaus Transform, Bivariate Resultant Elimination, Power Sums, and Separability -/

section TschirnhausInterop

private lemma natDegree_C_X_sub_map_C_eq {R : Type*} [CommRing R] (T : R[X]) :
    (C X - T.map C : R[X][X]).natDegree = T.natDegree := by
  rw [← neg_sub, natDegree_neg, natDegree_sub_C, natDegree_map_eq_of_injective C_injective]

private lemma natDegree_C_sub_eq {R : Type*} [CommRing R] (y : R) (T : R[X]) :
    (C y - T).natDegree = T.natDegree := by
  rw [← neg_sub, natDegree_neg, natDegree_sub_C]

private lemma map_evalRingHom_map_C {R : Type*} [CommRing R] (f : R[X]) (y : R) :
    (f.map C : R[X][X]).map (evalRingHom y) = f := by
  rw [Polynomial.map_map]
  have hid : (evalRingHom y).comp C = RingHom.id R := RingHom.ext fun r ↦ by simp
  rw [hid, Polynomial.map_id]

private lemma map_evalRingHom_C_X_sub_map_C {R : Type*} [CommRing R] (T : R[X]) (y : R) :
    (C X - T.map C : R[X][X]).map (evalRingHom y) = C y - T := by
  rw [Polynomial.map_sub, Polynomial.map_C, coe_evalRingHom, eval_X, map_evalRingHom_map_C]

/-- Evaluating the bivariate resultant `(f.map C).resultant (C X - T.map C)` at `y : R` yields
`f.resultant (C y - T) f.natDegree T.natDegree`. -/
theorem eval_bivariate_resultant_tschirnhaus {R : Type*} [CommRing R] (f T : R[X]) (y : R) :
    ((f.map C).resultant (C X - T.map C : R[X][X])).eval y =
      f.resultant (C y - T) f.natDegree T.natDegree := by
  change (evalRingHom y)
    ((f.map C).resultant (C X - T.map C : R[X][X])
      (f.map C : R[X][X]).natDegree (C X - T.map C : R[X][X]).natDegree) = _
  rw [← resultant_map_map, map_evalRingHom_map_C, map_evalRingHom_C_X_sub_map_C,
    natDegree_map_eq_of_injective C_injective, natDegree_C_X_sub_map_C_eq]

/-- Pointwise evaluation of `Polynomial.tschirnhausPolynomial f T` as the univariate resultant
`f.resultant (C y - T) f.natDegree T.natDegree`. -/
theorem eval_tschirnhausPolynomial_eq_resultant {R : Type*} [CommRing R] (f T : R[X]) (y : R) :
    (Polynomial.tschirnhausPolynomial f T).eval y =
      f.resultant (C y - T) f.natDegree T.natDegree := by
  rw [Polynomial.tschirnhausPolynomial_def]
  exact eval_bivariate_resultant_tschirnhaus f T y

/-- Pointwise evaluation of `Polynomial.tschirnhausPolynomial f T` with default resultant degree
bounds `f.resultant (C y - T)`. -/
theorem eval_tschirnhausPolynomial_eq_resultant_natDegree {R : Type*} [CommRing R]
    (f T : R[X]) (y : R) :
    (Polynomial.tschirnhausPolynomial f T).eval y = f.resultant (C y - T) := by
  rw [eval_tschirnhausPolynomial_eq_resultant, ← natDegree_C_sub_eq y T]

/-- **Tschirnhaus--Bivariate Resultant Elimination Bridge.**
Over any commutative ring `R`, `Polynomial.tschirnhausPolynomial f T` evaluates pointwise at `y : R`
to `f.resultant (C y - T) f.natDegree T.natDegree` and coincides with the bivariate resultant under
`Polynomial.Bivariate.swap` of `(C f, Y - C T)`. -/
theorem tschirnhausPolynomial_eq_resultantElimination {R : Type*} [CommRing R] (f T : R[X]) :
    (∀ y : R, (Polynomial.tschirnhausPolynomial f T).eval y =
      f.resultant (C y - T) f.natDegree T.natDegree) ∧
      Polynomial.tschirnhausPolynomial f T =
        (Polynomial.Bivariate.swap (C f : R[X][Y])).resultant
          (Polynomial.Bivariate.swap (Y - C T : R[X][Y])) := by
  refine ⟨fun y ↦ eval_tschirnhausPolynomial_eq_resultant f T y, ?_⟩
  rw [Polynomial.tschirnhausPolynomial_def, Polynomial.Bivariate.swap_C, map_sub,
    Polynomial.Bivariate.swap_Y, Polynomial.Bivariate.swap_C]

/-- **Algebraically Closed Tschirnhaus Projection Equivalence.**
Over an algebraically closed field `K`, for `f ≠ 0` and any `T : K[X]`, `y` is a root of
`Polynomial.tschirnhausPolynomial f T` if and only if `y = T.eval α` for some root `α` of `f`. -/
theorem eval_tschirnhausPolynomial_eq_zero_iff_exists_root {K : Type*} [Field K] [IsAlgClosed K]
    {f : K[X]} (hf : f ≠ 0) (T : K[X]) (y : K) :
    (Polynomial.tschirnhausPolynomial f T).eval y = 0 ↔
      ∃ α : K, f.eval α = 0 ∧ T.eval α = y := by
  have hg0 : Polynomial.tschirnhausPolynomial f T ≠ 0 :=
    Polynomial.ne_zero_tschirnhausPolynomial_field hf T
  have hs : f.Splits := IsAlgClosed.splits f
  rw [← IsRoot.def, ← mem_roots hg0, Polynomial.roots_tschirnhausPolynomial hs T,
    Multiset.mem_map]
  simp only [mem_roots hf, IsRoot.def]

/-- Bézoutian determinant identity for the bivariate Tschirnhaus pencil `(f.map C, C X - T.map C)`
over `R[X]`, for arbitrary `f T : R[X]` with `f.natDegree ≤ n` and `T.natDegree ≤ n`. -/
theorem det_bezoutianMatrix_tschirnhaus_eq_upToSign {R : Type*} [CommRing R] {n : ℕ}
    {f T : R[X]} (hf : f.natDegree ≤ n) (hT : T.natDegree ≤ n) :
    (Polynomial.bezoutianMatrix n (f.map C) (C X - T.map C : R[X][X])).det =
      (-1 : R[X]) ^ (n * (n - 1) / 2) *
        (f.map C).resultant (C X - T.map C : R[X][X]) n n := by
  have hf' : (f.map C : R[X][X]).natDegree ≤ n := natDegree_map_le.trans hf
  have hT' : (C X - T.map C : R[X][X]).natDegree ≤ n := by
    rw [natDegree_C_X_sub_map_C_eq]
    exact hT
  exact bezoutianMatrix_det_eq_resultant_upToSign hf' hT'

/-- Bézoutian determinant representation of `Polynomial.tschirnhausPolynomial f T` when `f` is
monic of degree `n` and `T.natDegree ≤ n`:
`(Polynomial.bezoutianMatrix n (f.map C) (C X - T.map C : R[X][X])).det =
  (-1 : R[X]) ^ (n * (n - 1) / 2) * Polynomial.tschirnhausPolynomial f T`. -/
theorem det_bezoutianMatrix_tschirnhaus_eq_monic {R : Type*} [CommRing R] {n : ℕ}
    {f T : R[X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hT : T.natDegree ≤ n) :
    (Polynomial.bezoutianMatrix n (f.map C) (C X - T.map C : R[X][X])).det =
      (-1 : R[X]) ^ (n * (n - 1) / 2) * Polynomial.tschirnhausPolynomial f T := by
  rw [det_bezoutianMatrix_tschirnhaus_eq_upToSign hdeg.le hT,
    ← hdeg, Polynomial.tschirnhausPolynomial_eq_resultant hf T (hdeg ▸ hT)]

/-- Recovery of `Polynomial.tschirnhausPolynomial f T` from the Bézoutian determinant of
`(f.map C, C X - T.map C)` when `f` is monic of degree `n` and `T.natDegree ≤ n`. -/
theorem tschirnhausPolynomial_eq_bezoutianMatrix_det_monic {R : Type*} [CommRing R] {n : ℕ}
    {f T : R[X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hT : T.natDegree ≤ n) :
    Polynomial.tschirnhausPolynomial f T =
      (-1 : R[X]) ^ (n * (n - 1) / 2) *
        (Polynomial.bezoutianMatrix n (f.map C) (C X - T.map C : R[X][X])).det := by
  rw [det_bezoutianMatrix_tschirnhaus_eq_monic hf hdeg hT, ← mul_assoc,
    neg_one_pow_mul_self, one_mul]

/-- Pointwise Bézoutian determinant evaluation of `Polynomial.tschirnhausPolynomial f T` when `f`
is monic of degree `n` and `T.natDegree ≤ n`. -/
theorem det_bezoutianMatrix_eval_tschirnhaus {R : Type*} [CommRing R] {n : ℕ}
    {f T : R[X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hT : T.natDegree ≤ n) (y : R) :
    (Polynomial.bezoutianMatrix n f (C y - T)).det =
      (-1 : R) ^ (n * (n - 1) / 2) * (Polynomial.tschirnhausPolynomial f T).eval y := by
  have h := congrArg (Polynomial.eval y) (det_bezoutianMatrix_tschirnhaus_eq_monic hf hdeg hT)
  rw [← coe_evalRingHom, Polynomial.det_bezoutianMatrix_map, coe_evalRingHom,
    map_evalRingHom_map_C, map_evalRingHom_C_X_sub_map_C] at h
  simpa only [coe_evalRingHom, eval_mul, eval_pow, eval_neg, eval_one] using h

/-- **Newton Power-Sum Bridge.**
Over a field `K` of characteristic zero, if `f : K[X]` is monic and splits over `K`, then
`Polynomial.tschirnhausPolynomial f T` coincides with `TauCeti.newtonPolynomial` constructed from
the trace power sums `k ↦ ∑_{α ∈ f.roots} T(α)^k`. -/
theorem tschirnhausPolynomial_eq_newtonPolynomial_powerSums {K : Type*} [Field K] [CharZero K]
    {f : K[X]} (hf : f.Monic) (hs : f.Splits) (T : K[X]) :
    Polynomial.tschirnhausPolynomial f T =
      TauCeti.newtonPolynomial (fun k ↦ (f.roots.map fun α ↦ T.eval α ^ k).sum) f.natDegree := by
  have hcard : Multiset.card (f.roots.map T.eval) = f.natDegree := by
    rw [Multiset.card_map, hs.natDegree_eq_card_roots]
  have hpow : (fun k ↦ ((f.roots.map T.eval).map (· ^ k)).sum) =
      fun k ↦ (f.roots.map fun α ↦ T.eval α ^ k).sum := by
    ext k
    simp only [Multiset.map_map, Function.comp_def]
  rw [Polynomial.tschirnhausPolynomial_eq_prod_roots hf hs T, ← hcard, ← hpow]
  exact (TauCeti.newtonPolynomial_sum_map_pow (f.roots.map T.eval)).symm

/-- Over any field `K`, the Tschirnhaus transform of any nonzero polynomial `f : K[X]` has
natural degree equal to `f.natDegree`. -/
theorem natDegree_tschirnhausPolynomial_field {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0)
    (T : K[X]) : (Polynomial.tschirnhausPolynomial f T).natDegree = f.natDegree := by
  let L := f.SplittingField
  let φ : K →+* L := algebraMap K L
  have hφ : Function.Injective φ := φ.injective
  have hfL : f.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hf
  have hsplit : (f.map φ).Splits := SplittingField.splits f
  have hmap := Polynomial.map_tschirnhausPolynomial_of_injective f T φ hφ
  rw [← natDegree_map_eq_of_injective hφ, hmap,
    Polynomial.tschirnhausPolynomial_eq_C_mul_prod_roots hsplit (T.map φ)]
  have hlc : (f.map φ).leadingCoeff ^ (C X - (T.map φ).map C : L[X][X]).natDegree ≠ 0 :=
    pow_ne_zero _ (leadingCoeff_ne_zero.mpr hfL)
  rw [natDegree_C_mul hlc, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
    ← hsplit.natDegree_eq_card_roots]
  exact natDegree_map_eq_of_injective hφ f

/-- **Bézoutian Separability and Admissibility Criterion.**
Over any field `K`, for `f ≠ 0`, the Bézoutian determinant of
`(tschirnhausPolynomial f T, (tschirnhausPolynomial f T).derivative)` is nonzero if and only if
`f` is separable and `T` is admissible for `f`. -/
theorem det_bezoutianMatrix_tschirnhaus_deriv_ne_zero_iff {K : Type*} [Field K] {f : K[X]}
    (hf : f ≠ 0) (T : K[X]) :
    (Polynomial.bezoutianMatrix f.natDegree (Polynomial.tschirnhausPolynomial f T)
        (Polynomial.tschirnhausPolynomial f T).derivative).det ≠ 0 ↔
      f.Separable ∧ Polynomial.TschirnhausAdmissible f T := by
  let g := Polynomial.tschirnhausPolynomial f T
  have hg0 : g ≠ 0 := Polynomial.ne_zero_tschirnhausPolynomial_field hf T
  have hg_deg : g.natDegree = f.natDegree := natDegree_tschirnhausPolynomial_field hf T
  have hmax : max g.natDegree g.derivative.natDegree = f.natDegree := by
    have hle : g.derivative.natDegree ≤ g.natDegree :=
      (Polynomial.natDegree_derivative_le (p := g)).trans (Nat.sub_le _ _)
    rw [max_eq_left hle, hg_deg]
  rw [Polynomial.det_bezoutianMatrix_ne_zero_iff_isCoprime (Or.inl hg0) hmax,
    ← Polynomial.separable_def, Polynomial.separable_tschirnhausPolynomial_iff hf T]

/-- Over any field `K`, if `f` is separable, then `T` is admissible for `f` if and only if the
Bézoutian determinant of `tschirnhausPolynomial f T` and its derivative is nonzero. -/
theorem tschirnhausAdmissible_iff_det_bezoutianMatrix_deriv_ne_zero {K : Type*} [Field K]
    {f : K[X]} (hf_sep : f.Separable) (T : K[X]) :
    Polynomial.TschirnhausAdmissible f T ↔
      (Polynomial.bezoutianMatrix f.natDegree (Polynomial.tschirnhausPolynomial f T)
        (Polynomial.tschirnhausPolynomial f T).derivative).det ≠ 0 := by
  rw [det_bezoutianMatrix_tschirnhaus_deriv_ne_zero_iff hf_sep.ne_zero T]
  exact ⟨fun hT ↦ ⟨hf_sep, hT⟩, fun h ↦ h.2⟩

/-- Over any field `K`, if `f` is separable, then `T` is admissible for `f` if and only if the
discriminant of `Polynomial.tschirnhausPolynomial f T` is nonzero. -/
theorem tschirnhausAdmissible_iff_discr_ne_zero {K : Type*} [Field K] {f : K[X]}
    (hf_sep : f.Separable) (T : K[X]) :
    Polynomial.TschirnhausAdmissible f T ↔ (Polynomial.tschirnhausPolynomial f T).discr ≠ 0 := by
  have hg0 : Polynomial.tschirnhausPolynomial f T ≠ 0 :=
    Polynomial.ne_zero_tschirnhausPolynomial_field hf_sep.ne_zero T
  rw [Polynomial.discr_ne_zero_iff hg0,
    Polynomial.separable_tschirnhausPolynomial_iff hf_sep.ne_zero T]
  exact ⟨fun hT ↦ ⟨hf_sep, hT⟩, fun h ↦ h.2⟩

end TschirnhausInterop

/-! ### 4. Hypothesis Sharpness and Concrete Examples -/

section SharpnessAndExamples

private lemma natDegree_X_pow_add_lt {R : Type*} [Semiring R] [Nontrivial R] {n : ℕ} {q : R[X]}
    (hq : q.natDegree < n) : ((X : R[X]) ^ n + q).natDegree = n := by
  rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hq),
    natDegree_X_pow]

private lemma rat_quad_add_one_separable : ((X : ℚ[X]) ^ 2 + 1).Separable := by
  rw [Polynomial.separable_def']
  refine ⟨1, C (-1 / 2 : ℚ) * X, ?_⟩
  have hf' : ((X : ℚ[X]) ^ 2 + 1).derivative = C (2 : ℚ) * X := by
    rw [derivative_add, derivative_X_pow, derivative_one, add_zero, Nat.cast_ofNat, pow_one,
      C_ofNat]
  rw [hf']
  calc
    (1 : ℚ[X]) * (X ^ 2 + 1) + C (-1 / 2 : ℚ) * X * (C (2 : ℚ) * X)
      = X ^ 2 + 1 + C (-1 / 2 * 2 : ℚ) * X ^ 2 := by rw [C_mul]; ring
    _ = 1 := by norm_num

private lemma coeff_two_mul_X_sub_two (k : ℕ) :
    ((2 : ℚ[X]) * X - 2).coeff k = if k = 1 then 2 else if k = 0 then -2 else 0 := by
  rw [show (2 : ℚ[X]) * X - 2 = C (2 : ℚ) * X - C (2 : ℚ) by rw [C_ofNat]]
  rcases k with _ | _ | k <;> simp [coeff_X]

private lemma coeff_rat_quad (k : ℕ) :
    ((X : ℚ[X]) ^ 2 - 2 * X + 2).coeff k =
      if k = 2 then 1 else if k = 1 then -2 else if k = 0 then 2 else 0 := by
  rw [show (X : ℚ[X]) ^ 2 - 2 * X + 2 = X ^ 2 - C (2 : ℚ) * X + C (2 : ℚ) by rw [C_ofNat]]
  rcases k with _ | _ | _ | k <;> simp [coeff_X, coeff_X_pow]

private lemma coeff_rat_square (k : ℕ) :
    ((X + 1 : ℚ[X]) ^ 2).coeff k =
      if k = 2 then 1 else if k = 1 then 2 else if k = 0 then 1 else 0 := by
  rw [show (X + 1 : ℚ[X]) ^ 2 = X ^ 2 + C (2 : ℚ) * X + 1 by rw [C_ofNat]; ring]
  rcases k with _ | _ | _ | k <;> simp [coeff_one, coeff_X, coeff_X_pow]

private lemma bezoutianMatrix_two_det {A : Type*} [CommRing A] (p q : A[X]) :
    (Polynomial.bezoutianMatrix 2 p q).det =
      (p.coeff 1 * q.coeff 0 - q.coeff 1 * p.coeff 0) *
        (p.coeff 3 * q.coeff 0 - q.coeff 3 * p.coeff 0 +
          (p.coeff 2 * q.coeff 1 - q.coeff 2 * p.coeff 1)) -
      (p.coeff 2 * q.coeff 0 - q.coeff 2 * p.coeff 0) *
        (p.coeff 2 * q.coeff 0 - q.coeff 2 * p.coeff 0) := by
  rw [Matrix.det_fin_two]
  simp [Polynomial.bezoutianMatrix_apply, Polynomial.bezoutianCoeff_def,
    Finset.sum_range_succ]
  ring

private lemma coeff_two_mul_X_add_two (k : ℕ) :
    ((2 : ℚ[X]) * X + 2).coeff k = if k = 1 then 2 else if k = 0 then 2 else 0 := by
  rw [show (2 : ℚ[X]) * X + 2 = C (2 : ℚ) * X + C (2 : ℚ) by rw [C_ofNat]]
  rcases k with _ | _ | k <;> simp [coeff_X]

private lemma coeff_bivar_quad_add_one (k : ℕ) :
    (((X : ℚ[X]) ^ 2 + 1).map C : ℚ[X][X]).coeff k =
      if k = 2 then (1 : ℚ[X]) else if k = 0 then (1 : ℚ[X]) else 0 := by
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  rcases k with _ | _ | _ | k <;> simp [coeff_one, coeff_X_pow]

private lemma coeff_bivar_C_X_sub_X_add_one (k : ℕ) :
    (C X - ((X : ℚ[X]) + 1).map C : ℚ[X][X]).coeff k =
      if k = 1 then (-1 : ℚ[X]) else if k = 0 then X - 1 else 0 := by
  rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  rcases k with _ | _ | k <;> simp [coeff_one, coeff_X]

private lemma coeff_bivar_C_X_sub_X_sq (k : ℕ) :
    (C X - ((X : ℚ[X]) ^ 2).map C : ℚ[X][X]).coeff k =
      if k = 2 then (-1 : ℚ[X]) else if k = 0 then X else 0 := by
  rw [Polynomial.map_pow, Polynomial.map_X]
  rcases k with _ | _ | _ | k <;> simp [coeff_X_pow]

private lemma coeff_zmod2_quad (k : ℕ) :
    ((X : (ZMod 2)[X]) ^ 2 + X + 1).coeff k =
      if k = 2 then (1 : ZMod 2) else if k = 1 then 1 else if k = 0 then 1 else 0 := by
  rcases k with _ | _ | _ | k <;> simp [coeff_one, coeff_X, coeff_X_pow]

private lemma coeff_bivar_zmod2_sub (k : ℕ) :
    (C X - ((X : (ZMod 2)[X]) ^ 2).map C : (ZMod 2)[X][X]).coeff k =
      if k = 2 then (-1 : (ZMod 2)[X]) else if k = 0 then X else 0 := by
  rw [Polynomial.map_pow, Polynomial.map_X]
  rcases k with _ | _ | _ | k <;> simp [coeff_X_pow]

/-- **Sharpness of Degree Bound in `bezoutianMatrix_det_eq_resultant_upToSign`.**
Over `ℚ`, for `n = 2`, `f = X ^ 3 + X` (exceeding degree `2`), and `g = 1`, the Bézoutian
determinant is `1` whereas `(-1) ^ 1 * f.resultant g 2 2 = 0`. -/
theorem bezoutianMatrix_det_degree_bound_sharpness :
    let f : ℚ[X] := X ^ 3 + X
    let g : ℚ[X] := 1
    (Polynomial.bezoutianMatrix 2 f g).det ≠
      (-1 : ℚ) ^ (2 * (2 - 1) / 2) * f.resultant g 2 2 := by
  intro f g
  have hdet : (Polynomial.bezoutianMatrix 2 f g).det = 1 := by
    rw [bezoutianMatrix_two_det]
    simp [f, g, coeff_one, coeff_X_pow, coeff_X]
  have hres : f.resultant g 2 2 = 0 := by
    rw [resultant_one_right]
    simp [f, coeff_X_pow, coeff_X]
  rw [hdet, hres, mul_zero]
  exact one_ne_zero

/-- **Sharpness of Positive-Dimension Hypothesis `0 < n` in Common-Root Equivalence.**
Over `ℂ`, at `n = 0` with `f = g = 0`, `max 0 0 = 0` and `0` is a common root, yet
`(Polynomial.bezoutianMatrix 0 f g).det = 1 ≠ 0`. -/
theorem det_bezoutianMatrix_zero_dim_sharpness :
    max (0 : ℂ[X]).natDegree (0 : ℂ[X]).natDegree = 0 ∧
      (∃ α : ℂ, (0 : ℂ[X]).eval α = 0 ∧ (0 : ℂ[X]).eval α = 0) ∧
      (Polynomial.bezoutianMatrix 0 (0 : ℂ[X]) 0).det ≠ 0 := by
  refine ⟨by simp, ⟨0, by simp⟩, ?_⟩
  rw [Matrix.det_fin_zero (R := ℂ)]
  exact one_ne_zero

/-- **Sharpness of `f ≠ 0` in `eval_tschirnhausPolynomial_eq_zero_iff_exists_root`.**
Over `ℂ`, for `f = 0`, `T = C 1`, and `y = 1`, `∃ α : ℂ, f.eval α = 0 ∧ T.eval α = 1` holds,
whereas `(Polynomial.tschirnhausPolynomial 0 (C 1)).eval 1 = 1 ≠ 0`. -/
theorem eval_tschirnhausPolynomial_zero_poly_sharpness :
    (∃ α : ℂ, (0 : ℂ[X]).eval α = 0 ∧ (C (1 : ℂ)).eval α = 1) ∧
      (Polynomial.tschirnhausPolynomial (0 : ℂ[X]) (C 1)).eval 1 ≠ 0 := by
  refine ⟨⟨0, by simp⟩, ?_⟩
  rw [Polynomial.tschirnhausPolynomial_C, natDegree_zero, pow_zero, eval_one]
  exact one_ne_zero

/-- **Sharpness of `IsAlgClosed K` in `det_bezoutianMatrix_eq_zero_iff_exists_common_root`.**
Over `ℝ`, `f = X ^ 2 + 1` and `g = X ^ 2 + 1` satisfy `max f.natDegree g.natDegree = 2 > 0` and
`(Polynomial.bezoutianMatrix 2 f g).det = 0`, yet `f` and `g` have no common real root. -/
theorem det_bezoutianMatrix_not_isAlgClosed_sharpness :
    let f : ℝ[X] := X ^ 2 + 1
    let g : ℝ[X] := X ^ 2 + 1
    max f.natDegree g.natDegree = 2 ∧
      (Polynomial.bezoutianMatrix 2 f g).det = 0 ∧
      ¬ ∃ α : ℝ, f.eval α = 0 ∧ g.eval α = 0 := by
  intro f g
  have hf_deg : f.natDegree = 2 := natDegree_X_pow_add_lt (by simp)
  refine ⟨by rw [show g = f from rfl, hf_deg, max_self], ?_, ?_⟩
  · rw [show g = f from rfl, Polynomial.bezoutianMatrix_self, Matrix.det_zero]
  · rintro ⟨α, hα, -⟩
    simp only [f, eval_add, eval_pow, eval_X, eval_one] at hα
    exact (add_pos_of_nonneg_of_pos (sq_nonneg α) zero_lt_one).ne' hα

-- Concrete sanity check: rational admissible quadratic `f = X ^ 2 + 1`, `T = X + 1`.
example :
    let f : ℚ[X] := X ^ 2 + 1
    let T : ℚ[X] := X + 1
    let g := Polynomial.tschirnhausPolynomial f T
    g = X ^ 2 - 2 * X + 2 ∧
      (Polynomial.bezoutianMatrix 2 (f.map C) (C X - T.map C : ℚ[X][X])).det = -g ∧
      (Polynomial.bezoutianMatrix 2 g g.derivative).det = -4 ∧
      Polynomial.TschirnhausAdmissible f T := by
  intro f T g
  have hf_deg : f.natDegree = 2 := natDegree_X_pow_add_lt (by simp)
  have hf_monic : f.Monic := by
    rw [Monic, leadingCoeff, hf_deg]
    simp [f, coeff_one, coeff_X_pow]
  have hT_deg : T.natDegree ≤ 2 := by
    have : T.natDegree = 1 := natDegree_X_add_C (1 : ℚ)
    omega
  have hg_eq : g = X ^ 2 - 2 * X + 2 := by
    dsimp only [g]
    rw [tschirnhausPolynomial_eq_bezoutianMatrix_det_monic hf_monic hf_deg hT_deg,
      show 2 * (2 - 1) / 2 = 1 by decide, pow_one, bezoutianMatrix_two_det]
    simp only [f, T, coeff_bivar_quad_add_one, coeff_bivar_C_X_sub_X_add_one,
      Nat.reduceEqDiff, ↓reduceIte]
    ring
  have hdet_pencil :
      (Polynomial.bezoutianMatrix 2 (f.map C) (C X - T.map C : ℚ[X][X])).det = -g := by
    rw [det_bezoutianMatrix_tschirnhaus_eq_monic hf_monic hf_deg hT_deg]
    simp [g]
  have hdet_deriv : (Polynomial.bezoutianMatrix 2 g g.derivative).det = -4 := by
    rw [hg_eq]
    have hd : ((X : ℚ[X]) ^ 2 - 2 * X + 2).derivative = 2 * X - 2 := by
      simp [derivative_sub, derivative_add]
      ring
    rw [hd, bezoutianMatrix_two_det]
    simp only [coeff_rat_quad, coeff_two_mul_X_sub_two]
    norm_num
  have hadm : Polynomial.TschirnhausAdmissible f T := by
    refine (tschirnhausAdmissible_iff_det_bezoutianMatrix_deriv_ne_zero
      rat_quad_add_one_separable T).mpr ?_
    rw [hf_deg, hdet_deriv]
    norm_num
  exact ⟨hg_eq, hdet_pencil, hdet_deriv, hadm⟩

-- Concrete sanity check: rational non-admissible quadratic `f = X ^ 2 + 1`, `T = X ^ 2`.
example :
    let f : ℚ[X] := X ^ 2 + 1
    let T : ℚ[X] := X ^ 2
    let g := Polynomial.tschirnhausPolynomial f T
    g = (X + 1) ^ 2 ∧
      (Polynomial.bezoutianMatrix 2 g g.derivative).det = 0 ∧
      ¬ Polynomial.TschirnhausAdmissible f T := by
  intro f T g
  have hf_deg : f.natDegree = 2 := natDegree_X_pow_add_lt (by simp)
  have hf_monic : f.Monic := by
    rw [Monic, leadingCoeff, hf_deg]
    simp [f, coeff_one, coeff_X_pow]
  have hT_deg : T.natDegree ≤ 2 := by rw [show T.natDegree = 2 from natDegree_X_pow 2]
  have hg_eq : g = (X + 1) ^ 2 := by
    dsimp only [g]
    rw [tschirnhausPolynomial_eq_bezoutianMatrix_det_monic hf_monic hf_deg hT_deg,
      show 2 * (2 - 1) / 2 = 1 by decide, pow_one, bezoutianMatrix_two_det]
    simp only [f, T, coeff_bivar_quad_add_one, coeff_bivar_C_X_sub_X_sq,
      Nat.reduceEqDiff, ↓reduceIte]
    ring
  have hdet_deriv : (Polynomial.bezoutianMatrix 2 g g.derivative).det = 0 := by
    rw [hg_eq]
    have hd : ((X + 1 : ℚ[X]) ^ 2).derivative = 2 * X + 2 := by
      rw [show (X + 1 : ℚ[X]) ^ 2 = X ^ 2 + 2 * X + 1 by ring]
      simp [derivative_add]
      ring
    rw [hd, bezoutianMatrix_two_det]
    simp only [coeff_rat_square, coeff_two_mul_X_add_two]
    norm_num
  have hadm : ¬ Polynomial.TschirnhausAdmissible f T := by
    intro hT
    have hne := (det_bezoutianMatrix_tschirnhaus_deriv_ne_zero_iff hf_monic.ne_zero T).mpr
      ⟨rat_quad_add_one_separable, hT⟩
    rw [hf_deg] at hne
    exact hne hdet_deriv
  exact ⟨hg_eq, hdet_deriv, hadm⟩

-- Concrete sanity check: complex Newton power-sum polynomial and common-root vanishing.
example :
    let f : ℂ[X] := X ^ 2 + 1
    let T : ℂ[X] := X + 1
    let g : ℂ[X] := X - C Complex.I
    Polynomial.tschirnhausPolynomial f T =
        TauCeti.newtonPolynomial (fun k ↦ (f.roots.map fun α ↦ T.eval α ^ k).sum) f.natDegree ∧
      (Polynomial.tschirnhausPolynomial f T).eval (1 + Complex.I) = 0 ∧
      (Polynomial.bezoutianMatrix 2 f g).det = 0 ∧
      f.resultant g 2 2 = 0 := by
  intro f T g
  have hf_deg : f.natDegree = 2 := natDegree_X_pow_add_lt (by simp)
  have hf_monic : f.Monic := by
    rw [Monic, leadingCoeff, hf_deg]
    simp [f, coeff_one, coeff_X_pow]
  have hf_splits : f.Splits := IsAlgClosed.splits f
  have hnewton := tschirnhausPolynomial_eq_newtonPolynomial_powerSums hf_monic hf_splits T
  have heval_zero : (Polynomial.tschirnhausPolynomial f T).eval (1 + Complex.I) = 0 := by
    rw [eval_tschirnhausPolynomial_eq_zero_iff_exists_root hf_monic.ne_zero T (1 + Complex.I)]
    exact ⟨Complex.I, by simp [f, Complex.I_sq], by simp [T, add_comm]⟩
  have hg_deg : g.natDegree = 1 := natDegree_X_sub_C Complex.I
  have hmax : max f.natDegree g.natDegree = 2 := by rw [hf_deg, hg_deg]; decide
  have hdet0 : (Polynomial.bezoutianMatrix 2 f g).det = 0 := by
    rw [det_bezoutianMatrix_eq_zero_iff_exists_common_root (by decide) hmax]
    exact ⟨Complex.I, by simp [f, Complex.I_sq], by simp [g]⟩
  have hres0 : f.resultant g 2 2 = 0 :=
    (resultant_eq_zero_iff_det_bezoutianMatrix_eq_zero hf_deg.le (by omega)).mpr hdet0
  exact ⟨hnewton, heval_zero, hdet0, hres0⟩

-- Concrete sanity check: characteristic-`2` cubic nullity and Sylvester vanishing.
example :
    let f : (ZMod 2)[X] := X ^ 3 + 1
    let g : (ZMod 2)[X] := X ^ 3 + X ^ 2
    Module.finrank (ZMod 2) (LinearMap.ker (Polynomial.bezoutianMatrix 3 f g).mulVecLin) = 1 ∧
      (Polynomial.bezoutianMatrix 3 f g).det = 0 ∧
      f.resultant g 3 3 = 0 ∧
      (f.sylvester g 3 3).det = 0 := by
  intro f g
  have hf_deg : f.natDegree = 3 := natDegree_X_pow_add_lt (by simp)
  have hg_deg : g.natDegree = 3 := natDegree_X_pow_add_lt (by simp)
  have hnull : Module.finrank (ZMod 2)
      (LinearMap.ker (Polynomial.bezoutianMatrix 3 f g).mulVecLin) = 1 := by
    rw [bezoutian_nullity_eq_gcd_natDegree_of_max_eq (by rw [hf_deg, hg_deg, max_self])]
    exact Polynomial.natDegree_gcd_zmod_two_cubic_witness
  have hdet0 : (Polynomial.bezoutianMatrix 3 f g).det = 0 := by
    rw [Polynomial.bezoutianMatrix_zmod_two_cubic_witness, Matrix.det_fin_three]
    decide
  have hres0 : f.resultant g 3 3 = 0 :=
    (resultant_eq_zero_iff_det_bezoutianMatrix_eq_zero hf_deg.le hg_deg.le).mpr hdet0
  exact ⟨hnull, hdet0, hres0, hres0⟩

-- Concrete sanity check: characteristic-`2` separable admissible Tschirnhaus transform.
example :
    let f : (ZMod 2)[X] := X ^ 2 + X + 1
    let T : (ZMod 2)[X] := X ^ 2
    let g := Polynomial.tschirnhausPolynomial f T
    g = f ∧
      (Polynomial.bezoutianMatrix 2 g g.derivative).det = 1 ∧
      Polynomial.TschirnhausAdmissible f T := by
  intro f T g
  have hf_deg : f.natDegree = 2 := by
    have h1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by simp [natDegree_X, natDegree_one])
    rw [show f = (X : (ZMod 2)[X]) ^ 2 + (X + 1) by ring]
    exact natDegree_X_pow_add_lt (by omega)
  have hf_monic : f.Monic := by
    rw [Monic, leadingCoeff, hf_deg]
    simp [f, coeff_one, coeff_X, coeff_X_pow]
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.ofNat_eq_zero ((ZMod 2)[X]) 2
  have hg_eq : g = f := by
    dsimp only [g]
    rw [tschirnhausPolynomial_eq_bezoutianMatrix_det_monic hf_monic hf_deg (by simp [T]),
      show 2 * (2 - 1) / 2 = 1 by decide, pow_one, bezoutianMatrix_two_det]
    simp only [f, T, coeff_map, coeff_zmod2_quad, coeff_bivar_zmod2_sub,
      Nat.reduceEqDiff, ↓reduceIte, C_0, C_1]
    have hneg : ∀ p : (ZMod 2)[X], -p = p := fun p ↦ by
      calc
        -p = -p + (2 : (ZMod 2)[X]) * p := by rw [h2, zero_mul, add_zero]
        _ = p := by ring
    have hsub : ∀ p q : (ZMod 2)[X], p - q = p + q := fun p q ↦ by rw [sub_eq_add_neg, hneg]
    simp only [hsub, hneg]
    ring_nf
    have h3 : (3 : (ZMod 2)[X]) = 1 := by
      rw [show (3 : (ZMod 2)[X]) = 2 + 1 by norm_num, h2, zero_add]
    rw [h3]
    ring
  have hf_deriv : f.derivative = 1 := by
    have h : f.derivative = 2 * X + 1 := by
      simp [f, derivative_add]
      ring
    rw [h, h2, zero_mul, zero_add]
  have hdet1 : (Polynomial.bezoutianMatrix 2 g g.derivative).det = 1 := by
    rw [hg_eq, hf_deriv]
    have h1 := det_bezoutianMatrix_one_right hf_monic
    rw [hf_deg] at h1
    rw [h1]
    decide
  have hf_sep : f.Separable := by
    rw [Polynomial.separable_def, hf_deriv]
    exact isCoprime_one_right
  have hadm : Polynomial.TschirnhausAdmissible f T := by
    refine (tschirnhausAdmissible_iff_det_bezoutianMatrix_deriv_ne_zero hf_sep T).mpr ?_
    rw [hf_deg, hdet1]
    exact one_ne_zero
  exact ⟨hg_eq, hdet1, hadm⟩

end SharpnessAndExamples

end PaperLib.Algebra.Polynomial
