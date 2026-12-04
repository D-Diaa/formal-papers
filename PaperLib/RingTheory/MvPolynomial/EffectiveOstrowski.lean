module

public import PaperLib.RingTheory.MvPolynomial.RuppertCriterion
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.NumberTheory.Height.LinearForm
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Subresultant.GCD

/-!
# Effective Ostrowski Reduction and Rational-Zero Bounds for Plane Curves

This module builds on Ruppert's PDE criterion
(`PaperLib.RingTheory.MvPolynomial.RuppertCriterion`) and affine Bézout intersection theory
(`PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection`) to establish two classical
effective theorems for affine plane curves:

1. **Effective Ostrowski good-reduction theorem over number fields**
   (`MvPolynomial.exists_effectiveOstrowski_certificate`): for a number field `K` and degree
   `d ≥ 2`, there exist uniform constants `C > 0` and `E : ℕ` (depending only on `K` and `d`) such
   that every `f ∈ (𝓞 K)[X₀, X₁]` of total degree `d` that is absolutely irreducible over `K`
   admits a nonzero certificate `Δ ∈ 𝓞 K` of multiplicative height at most `C * H ^ E` (whenever
   every coefficient of `f` has multiplicative height at most `H`) such that the reduction
   `f mod P` is absolutely irreducible over `𝓞 K ⧸ P` for every nonzero prime ideal `P` not
   containing `Δ`.
2. **Bézout rational-zero bound for non-absolutely-irreducible plane curves**
   (`MvPolynomial.finite_affineZeros_of_irreducible_not_isAbsolutelyIrreducible`,
   `MvPolynomial.natCard_affineZeros_le_sq_of_irreducible_not_isAbsolutelyIrreducible`): over any
   field `F` of characteristic zero, an irreducible polynomial `f ∈ F[X₀, X₁]` that is not
   absolutely irreducible has finitely many `F`-rational affine zeros, and at most
   `f.totalDegree ^ 2` of them.

## Main declarations

- `MvPolynomial.exists_effectiveOstrowski_certificate`: effective Ostrowski good-reduction
  certificate with uniform height bound over any number field.
- `MvPolynomial.finite_affineZeros_of_irreducible_not_isAbsolutelyIrreducible`: finiteness of
  `F`-rational affine zeros of an irreducible, non-absolutely-irreducible plane curve.
- `MvPolynomial.natCard_affineZeros_le_sq_of_irreducible_not_isAbsolutelyIrreducible`: `d ^ 2`
  cardinality bound on `F`-rational affine zeros of an irreducible,
  non-absolutely-irreducible plane curve.
- Concrete examples over `ℚ`:
  `MvPolynomial.isAbsolutelyIrreducible_X_zero_sq_add_X_one_sq_sub_one`,
  `MvPolynomial.finrank_ruppertSpace_X_zero_sq_add_X_one_sq_sub_one`,
  `MvPolynomial.irreducible_X_zero_sq_add_X_one_sq`,
  `MvPolynomial.not_isAbsolutelyIrreducible_X_zero_sq_add_X_one_sq`,
  `MvPolynomial.natCard_affineZeros_X_zero_sq_add_X_one_sq_le`.
-/

public section

open scoped NumberField Polynomial.Bivariate Matrix

namespace MvPolynomial

/-! ### 1. Bivariate, matrix-minor, and height helpers -/

section MatrixAndHeightHelpers

private lemma totalDegree_map_eq {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (p : MvPolynomial σ R) :
    (p.map φ).totalDegree = p.totalDegree := by
  classical simp only [totalDegree, support_map_of_injective p hφ]

private lemma degreeOf_map_eq {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (i : σ) (p : MvPolynomial σ R) :
    (p.map φ).degreeOf i = p.degreeOf i := by
  classical simp only [degreeOf_eq_sup, support_map_of_injective p hφ]

private lemma bivariate_coeff_coeff {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)
    (r j : ℕ) :
    (((Polynomial.Bivariate.equivMvPolynomial R).symm p).coeff r).coeff j =
      p.coeff (bidegExp j r) := by
  classical
  rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, coeff_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hmon : (Polynomial.Bivariate.equivMvPolynomial R).symm (monomial t (p.coeff t)) =
      Polynomial.C (Polynomial.C (p.coeff t) * Polynomial.X ^ t 0) * Polynomial.X ^ t 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul, map_mul,
      map_pow, map_pow, Polynomial.Bivariate.equivMvPolynomial_symm_C,
      Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
      Polynomial.Bivariate.equivMvPolynomial_symm_X_1, ← mul_assoc, ← Polynomial.C_pow,
      ← Polynomial.C_mul]
  rw [hmon, Polynomial.coeff_C_mul_X_pow]
  split_ifs with htr
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with htj
    · rw [coeff_monomial, ite_eq_left_iff.mpr fun h ↦
        (h (by ext i; fin_cases i <;> simp [htj, htr])).elim]
    · rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦
        (htj (by simpa using (congrFun (congrArg DFunLike.coe h) 0).symm)).elim]
  · rw [Polynomial.coeff_zero, coeff_monomial, ite_eq_right_iff.mpr fun h ↦
      (htr (by simpa using (congrFun (congrArg DFunLike.coe h) 1).symm)).elim]

private lemma bivariate_equiv_map_comm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Polynomial (Polynomial R)) :
    (Polynomial.Bivariate.equivMvPolynomial S) (p.map (Polynomial.mapRingHom φ)) =
      ((Polynomial.Bivariate.equivMvPolynomial R) p).map φ := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | monomial r c =>
    induction c using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, Polynomial.map_add, map_add, map_add, map_add, ha, hb]
    | monomial j a => simp [← Polynomial.C_mul_X_pow_eq_monomial]

private lemma bivariate_symm_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    (Polynomial.Bivariate.equivMvPolynomial S).symm (f.map φ) =
      ((Polynomial.Bivariate.equivMvPolynomial R).symm f).map (Polynomial.mapRingHom φ) := by
  apply (Polynomial.Bivariate.equivMvPolynomial S).injective
  rw [AlgEquiv.apply_symm_apply, bivariate_equiv_map_comm, AlgEquiv.apply_symm_apply]

private lemma natDegree_bivariate_symm {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    ((Polynomial.Bivariate.equivMvPolynomial R).symm p).natDegree = p.degreeOf 1 := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ ?_
    ext j
    rw [Polynomial.coeff_zero, bivariate_coeff_coeff]
    by_contra hne
    have := degreeOf_le_iff.mp (le_refl (p.degreeOf 1)) (bidegExp j r) (mem_support_iff.mpr hne)
    simp at this; omega
  · obtain ⟨s, hs, hs1⟩ : ∃ s ∈ p.support, s 1 = p.degreeOf 1 := by
      rw [degreeOf_eq_sup]
      obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp0)
        (fun s : Fin 2 →₀ ℕ ↦ s 1)
      exact ⟨s, hs, hmax.symm⟩
    refine Polynomial.le_natDegree_of_ne_zero fun h0 ↦ ?_
    have h1 := bivariate_coeff_coeff p (p.degreeOf 1) (s 0)
    rw [h0, Polynomial.coeff_zero, ← hs1, ← eq_bidegExp s] at h1
    exact mem_support_iff.mp hs h1.symm

private lemma exists_linearIndependent_cols {K J I : Type*} [Field K] [Finite J] [Fintype I]
    (M : Matrix J I K) :
    ∃ cols : Fin M.rank → I, LinearIndependent K (fun k ↦ M.col (cols k)) := by
  classical
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ := exists_linearIndependent K (Set.range M.col)
  have hS_fin : S.Finite := hS_li.finite
  let _ : Fintype S := hS_fin.fintype
  have hcard : Fintype.card S = M.rank := by
    rw [← finrank_span_eq_card hS_li, Subtype.range_coe, hS_span, ← M.rank_eq_finrank_span_cols]
  let eS : Fin M.rank ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  choose colOf hcolOf using fun x : S ↦ hS_sub x.2
  refine ⟨fun k ↦ colOf (eS k), ?_⟩
  have hfun : (fun k : Fin M.rank ↦ M.col (colOf (eS k))) = (Subtype.val : S → J → K) ∘ eS := by
    ext k j; exact congrFun (hcolOf (eS k)) j
  rw [hfun]
  exact hS_li.comp _ eS.injective

private lemma exists_submatrix_det_ne_zero_of_rank {K J I : Type*} [Field K]
    [Finite J] [Fintype I] (M : Matrix J I K) :
    ∃ (rows : Fin M.rank → J) (cols : Fin M.rank → I),
      (M.submatrix rows cols).det ≠ 0 := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨cols, hcols_li⟩ := exists_linearIndependent_cols M
  let B : Matrix J (Fin M.rank) K := M.submatrix id cols
  have hBrank : B.rank = M.rank := by
    rw [B.rank_eq_finrank_span_cols]
    have hBcol : B.col = fun k ↦ M.col (cols k) := rfl
    rw [hBcol]
    simpa [Fintype.card_fin] using finrank_span_eq_card hcols_li
  have hBtrank : Bᵀ.rank = M.rank := by rw [Matrix.rank_transpose, hBrank]
  obtain ⟨rows0, hrows0_li⟩ := exists_linearIndependent_cols Bᵀ
  let rows : Fin M.rank → J := fun k ↦ rows0 (Fin.cast hBtrank.symm k)
  have hrows_li : LinearIndependent K (fun k ↦ B.row (rows k)) :=
    hrows0_li.comp _ (Fin.cast_injective _)
  refine ⟨rows, cols, fun hdet ↦ ?_⟩
  let A : Matrix (Fin M.rank) (Fin M.rank) K := M.submatrix rows cols
  have hdetT : Aᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hcomb : ∑ k : Fin M.rank, v k • B.row (rows k) = 0 := by
    ext j
    simpa [Matrix.mulVec, dotProduct, A, B, mul_comm, Finset.sum_apply] using congrFun hAv j
  exact hv_ne (funext fun k ↦ Fintype.linearIndependent_iff.mp hrows_li v hcomb k)

private lemma finrank_ker_le_of_submatrix_det_ne_zero {L J I : Type*} [Field L]
    [Fintype I] {r : ℕ} (M : Matrix J I L) (rows : Fin r → J) (cols : Fin r → I)
    (hdet : (M.submatrix rows cols).det ≠ 0) :
    Module.finrank L (LinearMap.ker M.mulVecLin) ≤ Fintype.card I - r := by
  classical
  let A : Matrix (Fin r) (Fin r) L := M.submatrix rows cols
  let E : (Fin r → L) →ₗ[L] (I → L) :=
    { toFun := fun v i ↦ ∑ k : Fin r, if cols k = i then v k else 0
      map_add' := fun u v ↦ by
        ext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp }
  let T : (Fin r → L) →ₗ[L] (J → L) := M.mulVecLin.comp E
  have hT_rows (v : Fin r → L) (j : Fin r) : T v (rows j) = A.mulVec v j := by
    simp only [T, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, E,
      LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [A]
  have hA_inj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hT_inj : Function.Injective T := fun u v huv ↦ hA_inj (funext fun j ↦ by
    rw [← hT_rows u j, ← hT_rows v j, huv])
  have hr_le : r ≤ Module.finrank L (LinearMap.range M.mulVecLin) := calc
    r = Module.finrank L (Fin r → L) := by simp
    _ = Module.finrank L (LinearMap.range T) := (LinearEquiv.ofInjective T hT_inj).finrank_eq
    _ ≤ Module.finrank L (LinearMap.range M.mulVecLin) :=
      Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; exact ⟨E v, rfl⟩)
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  omega

private lemma mulHeight₁_natCast_le {K : Type*} [Field K] [NumberField K]
    {k M : ℕ} (hk : k ≤ M) (hM : 1 ≤ M) :
    Height.mulHeight₁ (k : K) ≤ (M : ℝ) ^ Module.finrank ℚ K := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Nat.cast_zero, Height.mulHeight₁_zero]
    exact one_le_pow₀ (by exact_mod_cast hM)
  · have : NeZero k := ⟨hk0⟩
    rw [NumberField.mulHeight₁_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk) _

private lemma mulHeight₁_ruppertMatrix_entry_le {K : Type*} [Field K] [NumberField K]
    {f : MvPolynomial (Fin 2) (𝓞 K)} {d m n : ℕ} (hm : m ≤ d) (hn : n ≤ d) {H : ℝ}
    (hH : ∀ s, Height.mulHeight₁ ((f.coeff s : 𝓞 K) : K) ≤ H)
    (ab : RuppertRow m n) (c : RuppertCol m n) :
    Height.mulHeight₁ (((ruppertMatrix f m n ab c : 𝓞 K) : K)) ≤
      (2 * (2 * d + 1 : ℝ) ^ 2) ^ Module.finrank ℚ K * H ^ 2 := by
  have hH1 : 1 ≤ H := (Height.one_le_mulHeight₁ _).trans (hH 0)
  have h2d1_cast : ((2 * d + 1 : ℕ) : ℝ) = 2 * (d : ℝ) + 1 := by push_cast; rfl
  have hpderiv_mul_mon (i : Fin 2) (t u : Fin 2 →₀ ℕ) (hu : u i ≤ 2 * d) :
      Height.mulHeight₁ (((pderiv i f * monomial t 1).coeff u : 𝓞 K) : K) ≤
        (2 * d + 1 : ℝ) ^ Module.finrank ℚ K * H := by
    rw [mul_comm, coeff_monomial_mul']
    split_ifs with hle
    · rw [one_mul, coeff_pderiv]
      have hcast' : ((f.coeff (u - t + Finsupp.single i 1) * (((u - t) i : 𝓞 K) + 1) : 𝓞 K) : K) =
          (((u - t) i + 1 : ℕ) : K) * (f.coeff (u - t + Finsupp.single i 1) : K) := by
        push_cast; ring
      rw [hcast']
      have hle' : (u - t) i + 1 ≤ 2 * d + 1 := by simp only [Finsupp.tsub_apply]; omega
      have hnat := mulHeight₁_natCast_le (K := K) hle' (by omega)
      rw [h2d1_cast] at hnat
      exact (Height.mulHeight₁_mul_le _ _).trans
        (mul_le_mul hnat (hH _) (Height.mulHeight₁_nonneg _) (by positivity))
    · rw [show ((0 : 𝓞 K) : K) = 0 from rfl, Height.mulHeight₁_zero]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hH1
  have hf_mul_pderiv_mon (i : Fin 2) (t u : Fin 2 →₀ ℕ) (ht : t i ≤ 2 * d + 1) :
      Height.mulHeight₁ (((f * pderiv i (monomial t 1)).coeff u : 𝓞 K) : K) ≤
        (2 * d + 1 : ℝ) ^ Module.finrank ℚ K * H := by
    rw [pderiv_monomial, one_mul, mul_comm, coeff_monomial_mul']
    split_ifs with hle
    · have hcast : (((t i : 𝓞 K) * f.coeff (u - (t - Finsupp.single i 1)) : 𝓞 K) : K) =
          ((t i : ℕ) : K) * (f.coeff (u - (t - Finsupp.single i 1)) : K) := by push_cast; rfl
      rw [hcast]
      have hnat := mulHeight₁_natCast_le (K := K) ht (by omega)
      rw [h2d1_cast] at hnat
      exact (Height.mulHeight₁_mul_le _ _).trans
        (mul_le_mul hnat (hH _) (Height.mulHeight₁_nonneg _) (by positivity))
    · rw [show ((0 : 𝓞 K) : K) = 0 from rfl, Height.mulHeight₁_zero]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hH1
  have hsub_bound (x y : 𝓞 K)
      (hx : Height.mulHeight₁ (x : K) ≤ (2 * d + 1 : ℝ) ^ Module.finrank ℚ K * H)
      (hy : Height.mulHeight₁ (y : K) ≤ (2 * d + 1 : ℝ) ^ Module.finrank ℚ K * H) :
      Height.mulHeight₁ (((x - y : 𝓞 K) : K)) ≤
        (2 * (2 * d + 1 : ℝ) ^ 2) ^ Module.finrank ℚ K * H ^ 2 := by
    rw [show ((x - y : 𝓞 K) : K) = (x : K) - (y : K) by push_cast; rfl]
    refine (Height.mulHeight₁_sub_le (x : K) (y : K)).trans ?_
    rw [NumberField.totalWeight_eq_finrank]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hx hy (Height.mulHeight₁_nonneg _)
      (by positivity)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ Module.finrank ℚ K)
    rw [mul_assoc]
    exact h1.trans_eq (by rw [mul_pow, pow_right_comm]; ring)
  cases c with
  | inl ij =>
    rw [ruppertMatrix_def]; dsimp only
    have heq : ruppertPDE f (monomial (bidegExp ij.1 ij.2) 1) 0 =
        pderiv 1 f * monomial (bidegExp ij.1 ij.2) 1 -
          f * pderiv 1 (monomial (bidegExp ij.1 ij.2) 1) := by
      rw [ruppertPDE_def]; simp; ring
    rw [heq, coeff_sub]
    exact hsub_bound _ _
      (hpderiv_mul_mon 1 _ _ (by simp; omega)) (hf_mul_pderiv_mon 1 _ _ (by simp; omega))
  | inr ij =>
    rw [ruppertMatrix_def]; dsimp only
    have heq : ruppertPDE f 0 (monomial (bidegExp ij.1 ij.2) 1) =
        f * pderiv 0 (monomial (bidegExp ij.1 ij.2) 1) -
          pderiv 0 f * monomial (bidegExp ij.1 ij.2) 1 := by
      rw [ruppertPDE_def]; simp
    rw [heq, coeff_sub]
    exact hsub_bound _ _
      (hf_mul_pderiv_mon 0 _ _ (by simp; omega)) (hpderiv_mul_mon 0 _ _ (by simp; omega))

private lemma mulHeight₁_det_le_of_entry_le {K : Type*} [Field K] [NumberField K]
    {r : ℕ} (A : Matrix (Fin r) (Fin r) K) {B : ℝ}
    (hA : ∀ i j, Height.mulHeight₁ (A i j) ≤ B) :
    Height.mulHeight₁ A.det ≤ (r.factorial : ℝ) ^ Module.finrank ℚ K * B ^ (r ^ 3) := by
  refine (Matrix.mulHeight₁_det_le_mulHeightAff_pow A).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, NumberField.totalWeight_eq_finrank]
  gcongr
  refine (pow_le_pow_left₀ (Height.mulHeightAff_pos _).le
    (Height.mulHeightAff_le_prod_mulHeight₁ _) r).trans ?_
  have hprod : ∏ p : Fin r × Fin r, Height.mulHeight₁ (A p.1 p.2) ≤ B ^ (r * r) := calc
    ∏ p : Fin r × Fin r, Height.mulHeight₁ (A p.1 p.2) ≤ ∏ _p : Fin r × Fin r, B :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Height.mulHeight₁_nonneg _) fun p _ ↦ hA p.1 p.2
    _ = B ^ (r * r) := by simp [Finset.prod_const, Fintype.card_prod]
  have hnn : 0 ≤ ∏ p : Fin r × Fin r, Height.mulHeight₁ (A p.1 p.2) :=
    Finset.prod_nonneg fun _ _ ↦ Height.mulHeight₁_nonneg _
  exact (pow_le_pow_left₀ hnn hprod r).trans_eq (by rw [← pow_mul]; ring)

private def polyProdExp (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => (d + 1) * (1 + polyProdExp d t)

private lemma polyProdExp_mono (d : ℕ) {a b : ℕ} (h : a ≤ b) :
    polyProdExp d a ≤ polyProdExp d b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    simp only [polyProdExp]
    have h1 := Nat.le_mul_of_pos_left (1 + polyProdExp d m) (Nat.succ_pos d)
    rw [Nat.succ_eq_add_one] at h1
    omega

private lemma mulHeight₁_coeff_mul_le {K : Type*} [Field K] [NumberField K]
    (p q : Polynomial K) {D : ℕ} (hp : p.natDegree ≤ D)
    {Bp Bq : ℝ} (hBp : 1 ≤ Bp) (hBq : 1 ≤ Bq)
    (hpH : ∀ r, Height.mulHeight₁ (p.coeff r) ≤ Bp)
    (hqH : ∀ r, Height.mulHeight₁ (q.coeff r) ≤ Bq) (k : ℕ) :
    Height.mulHeight₁ ((p * q).coeff k) ≤
      ((D + 1 : ℕ) : ℝ) ^ Module.finrank ℚ K * (Bp * Bq) ^ (D + 1) := by
  have hsum_eq : (p * q).coeff k =
      ∑ i ∈ Finset.range (D + 1), if i ≤ k then p.coeff i * q.coeff (k - i) else 0 := by
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff i * q.coeff j)]
    have h1 : ∑ i ∈ Finset.range (k + 1), p.coeff i * q.coeff (k - i) =
        ∑ i ∈ Finset.range (max (D + 1) (k + 1)),
          if i ≤ k then p.coeff i * q.coeff (k - i) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi ↦ ?_
    have hiD : D < i := by simp only [Finset.mem_range] at hi; omega
    split_ifs with hik
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hiD), zero_mul]
    · rfl
  rw [hsum_eq]
  have hne : (Finset.range (D + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos D)⟩
  refine (Height.mulHeight₁_sum_le hne _).trans ?_
  rw [Finset.card_range, NumberField.totalWeight_eq_finrank]
  gcongr
  calc
    ∏ i ∈ Finset.range (D + 1),
        Height.mulHeight₁ (if i ≤ k then p.coeff i * q.coeff (k - i) else 0) ≤
        ∏ _i ∈ Finset.range (D + 1), (Bp * Bq) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Height.mulHeight₁_nonneg _) fun i _ ↦ by
        split_ifs
        · exact (Height.mulHeight₁_mul_le _ _).trans
            (mul_le_mul (hpH i) (hqH (k - i)) (Height.mulHeight₁_nonneg _) (by positivity))
        · rw [Height.mulHeight₁_zero]; exact one_le_mul_of_one_le_of_one_le hBp hBq
    _ = (Bp * Bq) ^ (D + 1) := by simp

private lemma mulHeight₁_coeff_fin_prod_le {K : Type*} [Field K] [NumberField K]
    {d : ℕ} {B : ℝ} (hB : 1 ≤ B) :
    ∀ (t : ℕ) (q : Fin t → Polynomial K),
      (∀ j, (q j).natDegree ≤ d) →
      (∀ j r, Height.mulHeight₁ ((q j).coeff r) ≤ B) →
      ∀ k, Height.mulHeight₁ ((∏ j, q j).coeff k) ≤
        (((d + 1 : ℕ) : ℝ) ^ Module.finrank ℚ K * B) ^ polyProdExp d t
  | 0, _, _, _, k => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, polyProdExp, pow_zero]
    rw [Polynomial.coeff_one]; split_ifs <;> simp [Height.mulHeight₁_one, Height.mulHeight₁_zero]
  | t + 1, q, hdeg, hH, k => by
    rw [Fin.prod_univ_succ]
    set A : ℝ := ((d + 1 : ℕ) : ℝ) ^ Module.finrank ℚ K
    have hA1 : 1 ≤ A := one_le_pow₀ (by exact_mod_cast Nat.succ_pos d)
    have hAB1 : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA1 hB
    have ih := mulHeight₁_coeff_fin_prod_le hB t (fun j ↦ q j.succ)
      (fun j ↦ hdeg j.succ) (fun j r ↦ hH j.succ r)
    refine (mulHeight₁_coeff_mul_le (q 0) (∏ j : Fin t, q j.succ) (hdeg 0)
      hB (one_le_pow₀ hAB1) (hH 0) ih k).trans ?_
    have hexp_le : 1 + (d + 1) * polyProdExp d t ≤ polyProdExp d (t + 1) := by
      simp only [polyProdExp]
      have hmul : (d + 1) * (1 + polyProdExp d t) = (d + 1) * 1 + (d + 1) * polyProdExp d t :=
        Nat.mul_add ..
      omega
    calc
      A * (B * (A * B) ^ polyProdExp d t) ^ (d + 1) =
          A ^ (1 + (d + 1) * polyProdExp d t) * B ^ polyProdExp d (t + 1) := by
        simp only [polyProdExp]
        rw [mul_pow, mul_pow, ← pow_mul, pow_add, pow_one, mul_pow, ← pow_mul]; ring
      _ ≤ A ^ polyProdExp d (t + 1) * B ^ polyProdExp d (t + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 hexp_le) (by positivity)
      _ = (A * B) ^ polyProdExp d (t + 1) := (mul_pow A B _).symm

private lemma mulHeight₁_coeff_resultant_deriv_le {K : Type*} [Field K] [NumberField K]
    {f : MvPolynomial (Fin 2) (𝓞 K)} {d n : ℕ} (hd : 1 ≤ d) (hnd : n ≤ d)
    (hdeg0 : f.degreeOf 0 ≤ d)
    {H : ℝ} (hH : ∀ s, Height.mulHeight₁ ((f.coeff s : 𝓞 K) : K) ≤ H) (k : ℕ) :
    let P := (Polynomial.Bivariate.equivMvPolynomial (𝓞 K)).symm f
    Height.mulHeight₁ ((((P.resultant P.derivative n (n - 1)).coeff k : 𝓞 K) : K)) ≤
      (((2 * d).factorial : ℝ) ^ Module.finrank ℚ K) *
        ((((d + 1 : ℕ) : ℝ) * (d : ℝ)) ^ Module.finrank ℚ K * H) ^
          (polyProdExp d (2 * d) * (2 * d).factorial) := by
  intro P
  have hH1 : 1 ≤ H := (Height.one_le_mulHeight₁ _).trans (hH 0)
  let ι : 𝓞 K →+* K := algebraMap (𝓞 K) K
  let PK : Polynomial (Polynomial K) := (Polynomial.Bivariate.equivMvPolynomial K).symm (f.map ι)
  have hres_map : (P.resultant P.derivative n (n - 1)).map ι =
      PK.resultant PK.derivative n (n - 1) := by
    rw [show PK = P.map (Polynomial.mapRingHom ι) from bivariate_symm_map ι f,
      Polynomial.derivative_map, Polynomial.resultant_map_map]; rfl
  have hcoeff_eq : (((P.resultant P.derivative n (n - 1)).coeff k : 𝓞 K) : K) =
      (PK.resultant PK.derivative n (n - 1)).coeff k := by
    rw [← hres_map, Polynomial.coeff_map]
  rw [hcoeff_eq, ← Polynomial.psc_zero, Polynomial.psc_def, Polynomial.subresultantMatrix_zero,
    Matrix.det_apply, Polynomial.finsetSum_coeff]
  set s := n + (n - 1)
  have hs_le : s ≤ 2 * d := by omega
  have hPK_coeff_eq (r j : ℕ) : (PK.coeff r).coeff j = ι (f.coeff (bidegExp j r)) := by
    rw [bivariate_coeff_coeff, coeff_map]
  have hPK_deg (r : ℕ) : (PK.coeff r).natDegree ≤ d :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      rw [hPK_coeff_eq]
      have h0 : f.coeff (bidegExp j r) = 0 := by
        by_contra hne
        have := degreeOf_le_iff.mp hdeg0 (bidegExp j r) (mem_support_iff.mpr hne)
        simp at this; omega
      rw [h0, map_zero]
  set B : ℝ := (d : ℝ) ^ Module.finrank ℚ K * H
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hd)) hH1
  have hS_deg (i j : Fin s) :
      (Polynomial.sylvester PK PK.derivative n (n - 1) i j).natDegree ≤ d := by
    by_cases hlt : (j : ℕ) < n
    · rw [Polynomial.sylvester_apply_of_lt _ _ _ _ hlt]
      split_ifs
      · rw [Polynomial.coeff_derivative]
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun a ha ↦ ?_
        rw [← Nat.cast_add_one, Polynomial.coeff_mul_natCast,
          Polynomial.coeff_eq_zero_of_natDegree_lt ((hPK_deg _).trans_lt ha), zero_mul]
      · simp
    · rw [Polynomial.sylvester_apply_of_le _ _ _ _ (not_lt.mp hlt)]
      split_ifs <;> [exact hPK_deg _; simp]
  have hS_H (i j : Fin s) (a : ℕ) :
      Height.mulHeight₁ ((Polynomial.sylvester PK PK.derivative n (n - 1) i j).coeff a) ≤ B := by
    by_cases hlt : (j : ℕ) < n
    · rw [Polynomial.sylvester_apply_of_lt _ _ _ _ hlt]
      split_ifs with hcond
      · rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, Polynomial.coeff_mul_natCast]
        have hidx : (i : ℕ) - (j : ℕ) + 1 ≤ d := by omega
        exact (Height.mulHeight₁_mul_le _ _).trans (by
          rw [mul_comm (Height.mulHeight₁ _), hPK_coeff_eq]
          exact mul_le_mul (mulHeight₁_natCast_le hidx hd) (hH _)
            (Height.mulHeight₁_nonneg _) (by positivity))
      · rw [Polynomial.coeff_zero, Height.mulHeight₁_zero]; exact hB1
    · rw [Polynomial.sylvester_apply_of_le _ _ _ _ (not_lt.mp hlt)]
      split_ifs
      · rw [hPK_coeff_eq]
        exact (hH _).trans (le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ (by exact_mod_cast hd)))
      · rw [Polynomial.coeff_zero, Height.mulHeight₁_zero]; exact hB1
  have hterm_H (σ : Equiv.Perm (Fin s)) :
      Height.mulHeight₁
        ((Equiv.Perm.sign σ • ∏ j : Fin s,
          Polynomial.sylvester PK PK.derivative n (n - 1) (σ j) j).coeff k) ≤
        (((d + 1 : ℕ) : ℝ) ^ Module.finrank ℚ K * B) ^ polyProdExp d (2 * d) := by
    rw [AddMonoidAlgebra.coeff_smul_apply]
    have hsign : Height.mulHeight₁
        (Equiv.Perm.sign σ • (∏ j : Fin s,
          Polynomial.sylvester PK PK.derivative n (n - 1) (σ j) j).coeff k) =
        Height.mulHeight₁
          ((∏ j : Fin s, Polynomial.sylvester PK PK.derivative n (n - 1) (σ j) j).coeff k) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hsign]
    exact (mulHeight₁_coeff_fin_prod_le hB1 s _ (fun j ↦ hS_deg (σ j) j)
      (fun j a ↦ hS_H (σ j) j a) k).trans (pow_le_pow_right₀
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast Nat.succ_pos d)) hB1)
        (polyProdExp_mono d hs_le))
  have hbase_eq : ((d + 1 : ℕ) : ℝ) ^ Module.finrank ℚ K * B =
      (((d + 1 : ℕ) : ℝ) * (d : ℝ)) ^ Module.finrank ℚ K * H := by simp only [B, mul_pow]; ring
  have hbase1 : 1 ≤ (((d + 1 : ℕ) : ℝ) * (d : ℝ)) ^ Module.finrank ℚ K * H := by
    rw [← hbase_eq]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast Nat.succ_pos d)) hB1
  refine (Height.mulHeight₁_sum_le Finset.univ_nonempty _).trans ?_
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, NumberField.totalWeight_eq_finrank]
  have hfac_le : s.factorial ≤ (2 * d).factorial := Nat.factorial_le hs_le
  calc
    (s.factorial : ℝ) ^ Module.finrank ℚ K *
        ∏ σ : Equiv.Perm (Fin s), Height.mulHeight₁
          ((Equiv.Perm.sign σ • ∏ j : Fin s,
            Polynomial.sylvester PK PK.derivative n (n - 1) (σ j) j).coeff k) ≤
        ((2 * d).factorial : ℝ) ^ Module.finrank ℚ K *
          ∏ _σ : Equiv.Perm (Fin s),
            ((((d + 1 : ℕ) : ℝ) * (d : ℝ)) ^ Module.finrank ℚ K * H) ^ polyProdExp d (2 * d) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hfac_le) _)
        (Finset.prod_le_prod₀ (fun _ _ ↦ Height.mulHeight₁_nonneg _) fun σ _ ↦
          hbase_eq ▸ hterm_H σ)
        (Finset.prod_nonneg fun _ _ ↦ Height.mulHeight₁_nonneg _) (by positivity)
    _ = ((2 * d).factorial : ℝ) ^ Module.finrank ℚ K *
          ((((d + 1 : ℕ) : ℝ) * (d : ℝ)) ^ Module.finrank ℚ K * H) ^
            (polyProdExp d (2 * d) * s.factorial) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← pow_mul]
    _ ≤ ((2 * d).factorial : ℝ) ^ Module.finrank ℚ K *
          ((((d + 1 : ℕ) : ℝ) * (d : ℝ)) ^ Module.finrank ℚ K * H) ^
            (polyProdExp d (2 * d) * (2 * d).factorial) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase1 (Nat.mul_le_mul_left _ hfac_le))
        (by positivity)

end MatrixAndHeightHelpers

/-! ### 2. Effective Ostrowski good-reduction theorem over number fields -/

section EffectiveOstrowski

private lemma degreeOf_zero_pos_of_isAlgClosed_irreducible {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    {f : MvPolynomial (Fin 2) Ω} (hf : Irreducible f) (hd : 2 ≤ f.totalDegree) :
    1 ≤ f.degreeOf 0 := by
  by_contra h0
  have hdeg0 : f.degreeOf 0 = 0 := by omega
  let P := (Polynomial.Bivariate.equivMvPolynomial Ω).symm f
  let p : Polynomial Ω := P.map (Polynomial.evalRingHom 0)
  have hP_eq : P = p.map Polynomial.C := by
    ext r j
    rw [Polynomial.coeff_map, Polynomial.coeff_C]
    simp only [p, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    split_ifs with hj
    · subst hj
      rw [Polynomial.eval_eq_sum_range, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos _))).elim
    · rw [bivariate_coeff_coeff]
      by_contra hne
      have := degreeOf_le_iff.mp hdeg0.le (bidegExp j r) (mem_support_iff.mpr hne)
      simp at this; omega
  have hf_eq : f = Polynomial.aeval (X 1 : MvPolynomial (Fin 2) Ω) p := by
    have h1 := (Polynomial.Bivariate.equivMvPolynomial Ω).apply_symm_apply f
    rw [← h1]
    change (Polynomial.Bivariate.equivMvPolynomial Ω) P = _
    rw [hP_eq]
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [ha, hb]
    | monomial k c => simp [← Polynomial.C_mul_X_pow_eq_monomial, algebraMap_eq]
  let ret : MvPolynomial (Fin 2) Ω →+* Polynomial Ω := eval₂Hom Polynomial.C ![0, Polynomial.X]
  have hret_left (q : Polynomial Ω) : ret (Polynomial.aeval (X 1) q) = q := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp [ha, hb]
    | monomial k c =>
      simp [ret, Polynomial.aeval_monomial, algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]
  have hp_deg : 2 ≤ p.natDegree := by
    have hp_deg_eq : p.natDegree = P.natDegree := by
      rw [hP_eq, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]
    rw [hp_deg_eq, natDegree_bivariate_symm]
    have htot_le : f.totalDegree ≤ f.degreeOf 1 := Finset.sup_le fun s hs ↦ by
      have hs0 : s 0 = 0 := Nat.eq_zero_of_le_zero (hdeg0 ▸ degreeOf_le_iff.mp le_rfl s hs)
      have hs1 : s 1 ≤ f.degreeOf 1 := degreeOf_le_iff.mp le_rfl s hs
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; omega
    omega
  have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  have hp_nu : ¬ IsUnit p := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  have hnot_irr : ¬ Irreducible p := fun hirr ↦ by
    have h1 := IsAlgClosed.degree_eq_one_of_irreducible (k := Ω) hirr
    rw [Polynomial.degree_eq_natDegree hp_ne] at h1
    have : p.natDegree = 1 := by exact_mod_cast h1
    omega
  rw [irreducible_iff] at hnot_irr
  push Not at hnot_irr
  obtain ⟨a, b, hab, ha_nu, hb_nu⟩ := hnot_irr hp_nu
  rcases hf.isUnit_or_isUnit (by rw [hf_eq, hab, map_mul]) with hu | hu
  · exact ha_nu (by simpa [hret_left] using hu.map ret)
  · exact hb_nu (by simpa [hret_left] using hu.map ret)

private lemma degreeOf_pos_of_isAbsolutelyIrreducible {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} (hf : f.IsAbsolutelyIrreducible) (hd : 2 ≤ f.totalDegree) :
    1 ≤ f.degreeOf 0 ∧ 1 ≤ f.degreeOf 1 := by
  let Ω := AlgebraicClosure K
  have hfΩ : Irreducible (f.map (algebraMap K Ω)) := hf.1
  have htot : (f.map (algebraMap K Ω)).totalDegree = f.totalDegree :=
    totalDegree_map_eq (algebraMap K Ω).injective f
  have h0 : 1 ≤ f.degreeOf 0 := by
    rw [← degreeOf_map_eq (algebraMap K Ω).injective 0 f]
    exact degreeOf_zero_pos_of_isAlgClosed_irreducible hfΩ (by omega)
  have h1 : 1 ≤ f.degreeOf 1 := by
    let sw := Equiv.swap (0 : Fin 2) 1
    have hsw_id : (sw : Fin 2 → Fin 2) ∘ sw = id := funext fun i ↦ Equiv.swap_apply_self _ _ i
    have hsw_irr : Irreducible (rename sw (f.map (algebraMap K Ω))) :=
      (MulEquiv.irreducible_iff (renameEquiv Ω sw).toMulEquiv).mpr hfΩ
    have hsw_tot : (rename sw (f.map (algebraMap K Ω))).totalDegree = f.totalDegree := by
      rw [← htot]
      refine (totalDegree_rename_le sw _).antisymm ?_
      have h := totalDegree_rename_le sw (rename sw (f.map (algebraMap K Ω)))
      rwa [rename_rename, hsw_id, rename_id] at h
    have hsw_deg0 : (rename sw (f.map (algebraMap K Ω))).degreeOf 0 = f.degreeOf 1 := by
      change (rename sw (f.map (algebraMap K Ω))).degreeOf (sw 1) = f.degreeOf 1
      rw [degreeOf_rename_of_injective sw.injective]
      exact degreeOf_map_eq (algebraMap K Ω).injective 1 f
    rw [← hsw_deg0]
    exact degreeOf_zero_pos_of_isAlgClosed_irreducible hsw_irr (by omega)
  exact ⟨h0, h1⟩

private lemma resultant_deriv_ne_zero_of_irreducible {K : Type*} [Field K] [CharZero K]
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) (hn : 1 ≤ f.degreeOf 1) :
    let P := (Polynomial.Bivariate.equivMvPolynomial K).symm f
    P.resultant P.derivative (f.degreeOf 1) (f.degreeOf 1 - 1) ≠ 0 := by
  classical
  intro P
  have hP_irr : Irreducible P :=
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial K).symm.toMulEquiv).mpr hf
  have hP_deg : P.natDegree = f.degreeOf 1 := natDegree_bivariate_symm f
  have hP_prim : P.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r ⟨q, hq⟩ ↦
    (hP_irr.isUnit_or_isUnit hq).elim Polynomial.isUnit_C.mp fun h ↦ by
      have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h
      have h0 : P.natDegree = 0 := by
        rw [hq]
        exact Nat.eq_zero_of_le_zero
          (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, hq_deg]))
      omega
  let j : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hj_inj : Function.Injective j := IsFractionRing.injective (Polynomial K) (RatFunc K)
  let Prat : Polynomial (RatFunc K) := P.map j
  have hPrat_irr : Irreducible Prat :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP_prim).mp hP_irr
  have hPrat_deg : Prat.natDegree = f.degreeOf 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective hj_inj, hP_deg]
  have hgcd_deg : (EuclideanDomain.gcd Prat Prat.derivative).natDegree = 0 := by
    obtain ⟨a, b, hab⟩ := hPrat_irr.separable
    exact Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (hab ▸ dvd_add
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)))
  have hres_rat_ne : Prat.resultant Prat.derivative (f.degreeOf 1) (f.degreeOf 1 - 1) ≠ 0 := by
    rw [← Polynomial.psc_zero, ← hgcd_deg]
    exact Polynomial.psc_natDegree_gcd_ne_zero hPrat_irr.ne_zero hPrat_deg
      (by have := Polynomial.natDegree_derivative_le Prat; omega)
  intro h0
  apply hres_rat_ne
  rw [show Prat = P.map j from rfl, Polynomial.derivative_map, Polynomial.resultant_map_map, h0,
    map_zero]

private lemma squarefree_of_resultant_deriv_ne_zero {Ω : Type*} [Field Ω]
    {f : MvPolynomial (Fin 2) Ω} (hm : 1 ≤ f.degreeOf 0) (hn : 1 ≤ f.degreeOf 1)
    (hR1 : let P := (Polynomial.Bivariate.equivMvPolynomial Ω).symm f
      P.resultant P.derivative (f.degreeOf 1) (f.degreeOf 1 - 1) ≠ 0)
    (hR0 : let P := (Polynomial.Bivariate.equivMvPolynomial Ω).symm (rename (Equiv.swap 0 1) f)
      P.resultant P.derivative (f.degreeOf 0) (f.degreeOf 0 - 1) ≠ 0) :
    Squarefree f := by
  classical
  have hno_sq {g : MvPolynomial (Fin 2) Ω} (hg_deg : 1 ≤ g.degreeOf 1)
      (hR : let P := (Polynomial.Bivariate.equivMvPolynomial Ω).symm g
        P.resultant P.derivative (g.degreeOf 1) (g.degreeOf 1 - 1) ≠ 0)
      {q : MvPolynomial (Fin 2) Ω} (hq_deg : 1 ≤ q.degreeOf 1) (hdvd : q * q ∣ g) : False := by
    let e := (Polynomial.Bivariate.equivMvPolynomial Ω).symm
    let j : Polynomial Ω →+* RatFunc Ω := algebraMap (Polynomial Ω) (RatFunc Ω)
    have hj_inj : Function.Injective j := IsFractionRing.injective (Polynomial Ω) (RatFunc Ω)
    let P := (e g).map j
    let Q := (e q).map j
    have hP_deg : P.natDegree = g.degreeOf 1 := by
      rw [Polynomial.natDegree_map_eq_of_injective hj_inj, natDegree_bivariate_symm]
    have hQ_deg : Q.natDegree = q.degreeOf 1 := by
      rw [Polynomial.natDegree_map_eq_of_injective hj_inj, natDegree_bivariate_symm]
    have hQ_dvd_P : Q * Q ∣ P := by
      obtain ⟨r, hr⟩ := hdvd
      exact ⟨(e r).map j, by simp [P, Q, hr, map_mul]⟩
    have hQ_dvd_dP : Q ∣ P.derivative := by
      obtain ⟨r, hr⟩ := hQ_dvd_P
      rw [hr, Polynomial.derivative_mul, Polynomial.derivative_mul]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left Q _) (dvd_mul_right Q _)) r)
        (dvd_mul_of_dvd_left (dvd_mul_right Q Q) _)
    have hQ_dvd_gcd : Q ∣ EuclideanDomain.gcd P P.derivative :=
      EuclideanDomain.dvd_gcd (dvd_trans (dvd_mul_right Q Q) hQ_dvd_P) hQ_dvd_dP
    have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
    have hgcd_ne : EuclideanDomain.gcd P P.derivative ≠ 0 := fun h0 ↦
      hP_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hgcd_pos : 0 < (EuclideanDomain.gcd P P.derivative).natDegree := by
      have := Polynomial.natDegree_le_of_dvd hQ_dvd_gcd hgcd_ne; omega
    have hres0 : P.resultant P.derivative (g.degreeOf 1) (g.degreeOf 1 - 1) = 0 := by
      rw [← Polynomial.psc_zero]
      exact Polynomial.psc_eq_zero_of_lt_natDegree_gcd hP_deg.le
        (by have := Polynomial.natDegree_derivative_le P; omega) hgcd_pos
    apply hR
    apply hj_inj
    rw [map_zero, ← hres0, show P = (e g).map j from rfl, Polynomial.derivative_map,
      Polynomial.resultant_map_map]
  intro q hqq
  by_contra hq_nu
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, zero_dvd_iff] at hqq; rw [hqq, degreeOf_zero] at hm; omega
  have hq_tot : 1 ≤ q.totalDegree := by
    by_contra hlt; exact hq_nu ((isUnit_iff_totalDegree_eq_zero hq_ne).mpr (by omega))
  have hdeg_or : 1 ≤ q.degreeOf 0 ∨ 1 ≤ q.degreeOf 1 := by
    by_contra hboth; push Not at hboth
    have h0 : q.totalDegree ≤ 0 := Finset.sup_le fun s hs ↦ by
      have hs0 := degreeOf_le_iff.mp (le_refl (q.degreeOf 0)) s hs
      have hs1 := degreeOf_le_iff.mp (le_refl (q.degreeOf 1)) s hs
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; omega
    omega
  rcases hdeg_or with hq0 | hq1
  · have hswap_deg (p : MvPolynomial (Fin 2) Ω) :
        (rename (Equiv.swap (0 : Fin 2) 1) p).degreeOf 1 = p.degreeOf 0 := by
      change (rename (Equiv.swap (0 : Fin 2) 1) p).degreeOf ((Equiv.swap (0 : Fin 2) 1) 0) = _
      exact degreeOf_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective 0
    have hswap_dvd : rename (Equiv.swap (0 : Fin 2) 1) q * rename (Equiv.swap (0 : Fin 2) 1) q ∣
        rename (Equiv.swap (0 : Fin 2) 1) f := by
      obtain ⟨r, hr⟩ := hqq; exact ⟨rename (Equiv.swap (0 : Fin 2) 1) r, by simp [hr]⟩
    exact hno_sq (by rwa [hswap_deg]) (by rwa [hswap_deg]) (by rwa [hswap_deg]) hswap_dvd
  · exact hno_sq hn hR1 hq1 hqq

/-- **Effective Ostrowski good-reduction theorem over number fields.** For any number field `K` and
degree `d ≥ 2`, there exist uniform constants `C > 0` and `E : ℕ` (depending only on `K` and `d`)
such that every integral bivariate polynomial `f ∈ (𝓞 K)[X₀, X₁]` of total degree `d` that is
absolutely irreducible over `K` admits a nonzero certificate `Δ ∈ 𝓞 K` whose multiplicative height
is bounded by `C * H ^ E` (whenever every coefficient of `f` has multiplicative height at most `H`),
such that `f mod P` is absolutely irreducible over `𝓞 K ⧸ P` for every nonzero prime ideal
`P` of `𝓞 K` not containing `Δ`. -/
theorem exists_effectiveOstrowski_certificate (K : Type*) [Field K] [NumberField K]
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ (C : ℝ) (E : ℕ), 0 < C ∧
      ∀ (f : MvPolynomial (Fin 2) (𝓞 K)),
        f.totalDegree = d →
        (f.map (algebraMap (𝓞 K) K)).IsAbsolutelyIrreducible →
        ∃ Δ : 𝓞 K, Δ ≠ 0 ∧
          (∀ H : ℝ, (∀ s, Height.mulHeight₁ ((f.coeff s : 𝓞 K) : K) ≤ H) →
            Height.mulHeight₁ (Δ : K) ≤ C * H ^ E) ∧
          (∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Δ ∉ P.asIdeal →
            let _ : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
            (f.map (Ideal.Quotient.mk P.asIdeal)).IsAbsolutelyIrreducible) := by
  let W := Module.finrank ℚ K
  let Nmax := 2 * d * (d + 1)
  let C : ℝ :=
    (d.factorial : ℝ) ^ W *
      ((Nmax.factorial : ℝ) ^ W * ((2 * (2 * d + 1 : ℝ) ^ 2) ^ W) ^ (Nmax ^ 3)) *
      (((2 * d).factorial : ℝ) ^ W *
        ((((d + 1 : ℕ) : ℝ) * (d : ℝ)) ^ W) ^ (polyProdExp d (2 * d) * (2 * d).factorial)) ^ 2
  let E : ℕ := 3 + 2 * Nmax ^ 3 + 2 * (polyProdExp d (2 * d) * (2 * d).factorial)
  refine ⟨C, E, by positivity, fun f hdeg hf_abs ↦ ?_⟩
  let ι : 𝓞 K →+* K := algebraMap (𝓞 K) K
  have hι_inj : Function.Injective ι := IsFractionRing.injective (𝓞 K) K
  have hfK_tot : (f.map (algebraMap (𝓞 K) K)).totalDegree = d :=
    (totalDegree_map_eq hι_inj f).trans hdeg
  obtain ⟨hm_pos, hn_pos⟩ := degreeOf_pos_of_isAbsolutelyIrreducible hf_abs (by omega)
  set m := f.degreeOf 0
  set n := f.degreeOf 1
  have hmK : (f.map ι).degreeOf 0 = m := degreeOf_map_eq hι_inj 0 f
  have hnK : (f.map ι).degreeOf 1 = n := degreeOf_map_eq hι_inj 1 f
  have hm_le : m ≤ d := hdeg ▸ degreeOf_le_totalDegree f 0
  have hn_le : n ≤ d := hdeg ▸ degreeOf_le_totalDegree f 1
  have hm1 : 1 ≤ m := hmK ▸ hm_pos
  have hn1 : 1 ≤ n := hnK ▸ hn_pos
  have hsupp_ne : f.support.Nonempty :=
    support_nonempty.mpr fun h0 ↦ by rw [h0, totalDegree_zero] at hdeg; omega
  obtain ⟨s_tot, hs_tot_mem, hs_tot_eq⟩ : ∃ s ∈ f.support, s 0 + s 1 = d := by
    obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup f.support hsupp_ne
      (fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e)
    exact ⟨s, hs, by simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hmax.symm.trans hdeg⟩
  obtain ⟨s_0, hs_0_mem, hs_0_eq⟩ : ∃ s ∈ f.support, s 0 = m := by
    obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup f.support hsupp_ne (fun s : Fin 2 →₀ ℕ ↦ s 0)
    exact ⟨s, hs, hmax.symm.trans (degreeOf_eq_sup 0 f).symm⟩
  obtain ⟨s_1, hs_1_mem, hs_1_eq⟩ : ∃ s ∈ f.support, s 1 = n := by
    obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup f.support hsupp_ne (fun s : Fin 2 →₀ ℕ ↦ s 1)
    exact ⟨s, hs, hmax.symm.trans (degreeOf_eq_sup 1 f).symm⟩
  let c_tot := f.coeff s_tot
  let c_0 := f.coeff s_0
  let c_1 := f.coeff s_1
  let M_O := ruppertMatrix f m n
  let M_K := ruppertMatrix (f.map ι) m n
  have hMK_eq : M_K = M_O.map ι := (ruppertMatrix_map ι f m n).symm
  have hker_dim : Module.finrank K (LinearMap.ker M_K.mulVecLin) = 1 := by
    have heq := (ruppertSpaceEquivKer (f.map ι)).finrank_eq
    rw [hmK, hnK] at heq
    exact heq.symm.trans (finrank_ruppertSpace_eq_one_of_isAbsolutelyIrreducible hf_abs)
  set N := Fintype.card (RuppertCol m n)
  have hN_eq : N = m * (n + 1) + (m + 1) * n := card_ruppertCol m n
  have hN_le : N ≤ Nmax := by
    have hNmax_eq : Nmax = 2 * d * (d + 1) := rfl
    rw [hN_eq, hNmax_eq]; nlinarith
  have hr_eq : M_K.rank = N - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M_K.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, hker_dim] at hrn
    change M_K.rank + 1 = N at hrn; omega
  obtain ⟨rows, cols, hdet_K⟩ := exists_submatrix_det_ne_zero_of_rank M_K
  let Δ_rup : 𝓞 K := (M_O.submatrix rows cols).det
  have hΔ_rup_map : ι Δ_rup = (M_K.submatrix rows cols).det := by
    have hsub : M_K.submatrix rows cols = (M_O.submatrix rows cols).map ι := by
      ext i j; simp [hMK_eq]
    rw [hsub]
    exact RingHom.map_det ι (M_O.submatrix rows cols)
  have hΔ_rup_ne : Δ_rup ≠ 0 := fun h0 ↦ hdet_K (by rw [← hΔ_rup_map, h0, map_zero])
  let e_O := (Polynomial.Bivariate.equivMvPolynomial (𝓞 K)).symm
  let P1 := e_O f
  let R1 : Polynomial (𝓞 K) := P1.resultant P1.derivative n (n - 1)
  have hR1_ne : R1 ≠ 0 := fun h0 ↦
    resultant_deriv_ne_zero_of_irreducible hf_abs.irreducible hn_pos (by
      change ((Polynomial.Bivariate.equivMvPolynomial K).symm (f.map ι)).resultant
        ((Polynomial.Bivariate.equivMvPolynomial K).symm (f.map ι)).derivative
        ((f.map ι).degreeOf 1) ((f.map ι).degreeOf 1 - 1) = 0
      rw [hnK, bivariate_symm_map ι f, Polynomial.derivative_map, Polynomial.resultant_map_map]
      exact (congrArg (Polynomial.map ι) h0).trans (Polynomial.map_zero ι))
  obtain ⟨k1, hk1⟩ : ∃ k1, R1.coeff k1 ≠ 0 := by
    by_contra hall; push Not at hall; exact hR1_ne (by ext k; rw [hall k, Polynomial.coeff_zero])
  let sw := Equiv.swap (0 : Fin 2) 1
  let f_sw : MvPolynomial (Fin 2) (𝓞 K) := rename sw f
  let P0 := e_O f_sw
  let R0 : Polynomial (𝓞 K) := P0.resultant P0.derivative m (m - 1)
  have hf_sw_deg1 : f_sw.degreeOf 1 = m := by
    change (rename sw f).degreeOf (sw 0) = m
    exact degreeOf_rename_of_injective sw.injective 0
  have hf_sw_deg0 : f_sw.degreeOf 0 = n := by
    change (rename sw f).degreeOf (sw 1) = n
    exact degreeOf_rename_of_injective sw.injective 1
  have hR0_ne : R0 ≠ 0 := by
    have hfK_sw_irr : Irreducible (f_sw.map ι) := by
      rw [show f_sw.map ι = rename sw (f.map ι) from map_rename ι sw f]
      exact (MulEquiv.irreducible_iff (renameEquiv K sw).toMulEquiv).mpr hf_abs.irreducible
    have hfK_sw_deg1 : (f_sw.map ι).degreeOf 1 = m :=
      (degreeOf_map_eq hι_inj 1 f_sw).trans hf_sw_deg1
    intro h0
    exact resultant_deriv_ne_zero_of_irreducible hfK_sw_irr (by omega) (by
      rw [hfK_sw_deg1, bivariate_symm_map ι f_sw, Polynomial.derivative_map,
        Polynomial.resultant_map_map]
      exact (congrArg (Polynomial.map ι) h0).trans (Polynomial.map_zero ι))
  obtain ⟨k0, hk0⟩ : ∃ k0, R0.coeff k0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hR0_ne (by ext k; rw [hall k, Polynomial.coeff_zero])
  let Δ_sqf1 := R1.coeff k1
  let Δ_sqf0 := R0.coeff k0
  let Δ : 𝓞 K := (d.factorial : 𝓞 K) * c_tot * c_0 * c_1 * Δ_rup * Δ_sqf1 * Δ_sqf0
  have hΔ_ne : Δ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
        (mem_support_iff.mp hs_tot_mem)) (mem_support_iff.mp hs_0_mem))
      (mem_support_iff.mp hs_1_mem)) hΔ_rup_ne) hk1) hk0
  refine ⟨Δ, hΔ_ne, ?_, ?_⟩
  · intro H hH
    have hH1 : 1 ≤ H := (Height.one_le_mulHeight₁ _).trans (hH 0)
    have hH_fac : Height.mulHeight₁ (((d.factorial : 𝓞 K) : K)) ≤ (d.factorial : ℝ) ^ W := by
      have : NeZero d.factorial := ⟨Nat.factorial_ne_zero d⟩
      simpa using (NumberField.mulHeight₁_natCast (K := K) d.factorial).le
    have hH_rup : Height.mulHeight₁ (Δ_rup : K) ≤
        ((Nmax.factorial : ℝ) ^ W *
          ((2 * (2 * d + 1 : ℝ) ^ 2) ^ W) ^ (Nmax ^ 3)) * H ^ (2 * Nmax ^ 3) := by
      change Height.mulHeight₁ (ι Δ_rup) ≤ _; rw [hΔ_rup_map]
      set Brup : ℝ := (2 * (2 * d + 1 : ℝ) ^ 2) ^ W * H ^ 2
      have hBrup1 : 1 ≤ Brup := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith)) (one_le_pow₀ hH1)
      refine (mulHeight₁_det_le_of_entry_le (B := Brup) _ fun i j ↦ ?_).trans ?_
      · rw [Matrix.submatrix_apply, hMK_eq, Matrix.map_apply]
        exact mulHeight₁_ruppertMatrix_entry_le hm_le hn_le hH (rows i) (cols j)
      · have hr_le : M_K.rank ≤ Nmax := by omega
        calc
          (M_K.rank.factorial : ℝ) ^ W * Brup ^ (M_K.rank ^ 3) ≤
              (Nmax.factorial : ℝ) ^ W * Brup ^ (Nmax ^ 3) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _)
                (by exact_mod_cast Nat.factorial_le hr_le) _)
              (pow_le_pow_right₀ hBrup1 (Nat.pow_le_pow_left hr_le 3))
              (by positivity) (by positivity)
          _ = ((Nmax.factorial : ℝ) ^ W *
                ((2 * (2 * d + 1 : ℝ) ^ 2) ^ W) ^ (Nmax ^ 3)) * H ^ (2 * Nmax ^ 3) := by
            simp only [Brup, mul_pow, ← pow_mul]; ring
    have hH_sqf1 : Height.mulHeight₁ (Δ_sqf1 : K) ≤
        (((2 * d).factorial : ℝ) ^ W *
          ((((d + 1 : ℕ) : ℝ) * (d : ℝ)) ^ W) ^ (polyProdExp d (2 * d) * (2 * d).factorial)) *
          H ^ (polyProdExp d (2 * d) * (2 * d).factorial) := by
      simpa only [mul_pow, mul_assoc] using
        mulHeight₁_coeff_resultant_deriv_le (by omega) hn_le hm_le hH k1
    have hH_sw (s : Fin 2 →₀ ℕ) : Height.mulHeight₁ ((f_sw.coeff s : 𝓞 K) : K) ≤ H := by
      have hsw_id : (sw : Fin 2 → Fin 2) ∘ sw = id := funext fun i ↦ Equiv.swap_apply_self _ _ i
      have hcoeff := coeff_rename_mapDomain sw sw.injective f (Finsupp.mapDomain sw s)
      rw [← Finsupp.mapDomain_comp, hsw_id, Finsupp.mapDomain_id] at hcoeff
      change Height.mulHeight₁ (((rename sw f).coeff s : 𝓞 K) : K) ≤ H
      rw [hcoeff]; exact hH _
    have hH_sqf0 : Height.mulHeight₁ (Δ_sqf0 : K) ≤
        (((2 * d).factorial : ℝ) ^ W *
          ((((d + 1 : ℕ) : ℝ) * (d : ℝ)) ^ W) ^ (polyProdExp d (2 * d) * (2 * d).factorial)) *
          H ^ (polyProdExp d (2 * d) * (2 * d).factorial) := by
      simpa only [mul_pow, mul_assoc] using
        mulHeight₁_coeff_resultant_deriv_le (by omega) hm_le (hf_sw_deg0 ▸ hn_le) hH_sw k0
    have hmul_le : Height.mulHeight₁ (Δ : K) ≤
        Height.mulHeight₁ (((d.factorial : 𝓞 K) : K)) *
          Height.mulHeight₁ (c_tot : K) * Height.mulHeight₁ (c_0 : K) *
          Height.mulHeight₁ (c_1 : K) * Height.mulHeight₁ (Δ_rup : K) *
          Height.mulHeight₁ (Δ_sqf1 : K) * Height.mulHeight₁ (Δ_sqf0 : K) := by
      simp only [Δ]
      refine (Height.mulHeight₁_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine (Height.mulHeight₁_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine (Height.mulHeight₁_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine (Height.mulHeight₁_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine (Height.mulHeight₁_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact Height.mulHeight₁_mul_le _ _
    refine hmul_le.trans ((mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
      (mul_le_mul hH_fac (hH s_tot) (Height.mulHeight₁_nonneg _) (by positivity))
      (hH s_0) (Height.mulHeight₁_nonneg _) (by positivity))
      (hH s_1) (Height.mulHeight₁_nonneg _) (by positivity))
      hH_rup (Height.mulHeight₁_nonneg _) (by positivity))
      hH_sqf1 (Height.mulHeight₁_nonneg _) (by positivity))
      hH_sqf0 (Height.mulHeight₁_nonneg _) (by positivity)).trans_eq ?_)
    simp only [C, E, pow_add, pow_mul]; ring
  · intro P hΔP
    let _ : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
    let Ω := AlgebraicClosure (𝓞 K ⧸ P.asIdeal)
    let π : 𝓞 K →+* 𝓞 K ⧸ P.asIdeal := Ideal.Quotient.mk P.asIdeal
    let φ : 𝓞 K →+* Ω := (algebraMap (𝓞 K ⧸ P.asIdeal) Ω).comp π
    have hφ_ne (x : 𝓞 K) (hx : x ∉ P.asIdeal) : φ x ≠ 0 := fun h0 ↦
      hx (Ideal.Quotient.eq_zero_iff_mem.mp ((algebraMap (𝓞 K ⧸ P.asIdeal) Ω).injective
        (by simpa [φ] using h0)))
    have hsplit {a b : 𝓞 K} (hab : a * b ∉ P.asIdeal) : a ∉ P.asIdeal ∧ b ∉ P.asIdeal :=
      ⟨fun ha ↦ hab (P.asIdeal.mul_mem_right b ha), fun hb ↦ hab (P.asIdeal.mul_mem_left a hb)⟩
    obtain ⟨h6, hsqf0_P⟩ := hsplit hΔP
    obtain ⟨h5, hsqf1_P⟩ := hsplit h6
    obtain ⟨h4, hrup_P⟩ := hsplit h5
    obtain ⟨h3, hc1_P⟩ := hsplit h4
    obtain ⟨h2, hc0_P⟩ := hsplit h3
    obtain ⟨hfac_P, hctot_P⟩ := hsplit h2
    let fΩ : MvPolynomial (Fin 2) Ω := f.map φ
    rw [isAbsolutelyIrreducible_iff, show (f.map π).map (algebraMap (𝓞 K ⧸ P.asIdeal) Ω) = fΩ
      by rw [map_map]]
    have htot_Ω : fΩ.totalDegree = d := le_antisymm
      ((Finset.sup_mono (support_map_subset φ f)).trans_eq hdeg)
      (by
        have hne : fΩ.coeff s_tot ≠ 0 := by rw [coeff_map]; exact hφ_ne c_tot hctot_P
        simpa [Finsupp.sum_fintype, Fin.sum_univ_two, hs_tot_eq] using
          le_totalDegree (mem_support_iff.mpr hne))
    have hdeg0_Ω : fΩ.degreeOf 0 = m := by
      apply le_antisymm
      · rw [degreeOf_eq_sup]; exact (Finset.sup_mono (support_map_subset φ f)).trans_eq
          (degreeOf_eq_sup 0 f).symm
      · exact hs_0_eq ▸ degreeOf_le_iff.mp (le_refl (fΩ.degreeOf 0)) s_0
          (mem_support_iff.mpr (by rw [coeff_map]; exact hφ_ne c_0 hc0_P))
    have hdeg1_Ω : fΩ.degreeOf 1 = n := by
      apply le_antisymm
      · rw [degreeOf_eq_sup]; exact (Finset.sup_mono (support_map_subset φ f)).trans_eq
          (degreeOf_eq_sup 1 f).symm
      · exact hs_1_eq ▸ degreeOf_le_iff.mp (le_refl (fΩ.degreeOf 1)) s_1
          (mem_support_iff.mpr (by rw [coeff_map]; exact hφ_ne c_1 hc1_P))
    have hchar_Ω : ringChar Ω = 0 ∨ fΩ.totalDegree < ringChar Ω := by
      by_cases hc : ringChar Ω = 0
      · exact Or.inl hc
      · right; by_contra hle; push Not at hle
        obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hc) (htot_Ω ▸ hle)
        apply hφ_ne (d.factorial : 𝓞 K) hfac_P
        rw [map_natCast, hq, Nat.cast_mul, ringChar.Nat.cast_ringChar, zero_mul]
    have hfinrank_le : Module.finrank Ω (RuppertSpace fΩ) ≤ 1 := by
      rw [(ruppertSpaceEquivKer fΩ).finrank_eq, hdeg0_Ω, hdeg1_Ω,
        show ruppertMatrix fΩ m n = M_O.map φ from (ruppertMatrix_map φ f m n).symm]
      have hdet_Ω : ((M_O.map φ).submatrix rows cols).det ≠ 0 := by
        rw [Matrix.submatrix_map]
        exact (RingHom.map_det φ (M_O.submatrix rows cols)) ▸ hφ_ne Δ_rup hrup_P
      have hle := finrank_ker_le_of_submatrix_det_ne_zero (M_O.map φ) rows cols hdet_Ω
      have hN_pos : 1 ≤ N := by rw [hN_eq]; nlinarith
      omega
    have hR1_Ω : let P := (Polynomial.Bivariate.equivMvPolynomial Ω).symm fΩ
        P.resultant P.derivative (fΩ.degreeOf 1) (fΩ.degreeOf 1 - 1) ≠ 0 := fun h0 ↦ by
      have hres_eq : ((Polynomial.Bivariate.equivMvPolynomial Ω).symm fΩ).resultant
          ((Polynomial.Bivariate.equivMvPolynomial Ω).symm fΩ).derivative n (n - 1) =
          R1.map φ := by
        rw [bivariate_symm_map φ f, Polynomial.derivative_map, Polynomial.resultant_map_map]; rfl
      rw [hdeg1_Ω, hres_eq] at h0
      have hk := congrArg (fun p : Polynomial Ω ↦ p.coeff k1) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      exact hφ_ne Δ_sqf1 hsqf1_P hk
    have hR0_Ω : let P := (Polynomial.Bivariate.equivMvPolynomial Ω).symm (rename sw fΩ)
        P.resultant P.derivative (fΩ.degreeOf 0) (fΩ.degreeOf 0 - 1) ≠ 0 := fun h0 ↦ by
      have hres_eq : ((Polynomial.Bivariate.equivMvPolynomial Ω).symm (rename sw fΩ)).resultant
          ((Polynomial.Bivariate.equivMvPolynomial Ω).symm (rename sw fΩ)).derivative m (m - 1) =
          R0.map φ := by
        rw [show rename sw fΩ = f_sw.map φ from (map_rename φ sw f).symm,
          bivariate_symm_map φ f_sw, Polynomial.derivative_map, Polynomial.resultant_map_map]; rfl
      rw [hdeg0_Ω, hres_eq] at h0
      have hk := congrArg (fun p : Polynomial Ω ↦ p.coeff k0) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      exact hφ_ne Δ_sqf0 hsqf0_P hk
    have hsqf_Ω : Squarefree fΩ :=
      squarefree_of_resultant_deriv_ne_zero (hdeg0_Ω ▸ hm1) (hdeg1_Ω ▸ hn1) hR1_Ω hR0_Ω
    by_contra hnot_irr
    have := two_le_finrank_ruppertSpace_of_not_irreducible (by omega : 1 ≤ fΩ.totalDegree)
      hsqf_Ω hnot_irr hchar_Ω
    omega

end EffectiveOstrowski

/-! ### 3. Bézout rational-zero bound for non-absolutely-irreducible plane curves -/

section NonAbsIrredBezout

private lemma mem_range_algebraMap_of_forall_algEquiv_eq {F : Type*} [Field F] [CharZero F]
    (x : AlgebraicClosure F) (hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ x = x) :
    x ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
  classical
  let Ω := AlgebraicClosure F
  have hx_int : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  let p : Polynomial F := minpoly F x
  have hp_irr : Irreducible p := minpoly.irreducible hx_int
  have hp_monic : p.Monic := minpoly.monic hx_int
  have hcard : (p.map (algebraMap F Ω)).roots.card = p.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F Ω).injective]
    exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
  have hroots_eq (y : Ω) (hy : y ∈ (p.map (algebraMap F Ω)).roots) : y = x := by
    have hy_root : Polynomial.aeval y p = 0 := by
      have h1 := (Polynomial.mem_roots (Polynomial.map_ne_zero hp_monic.ne_zero)).mp hy
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at h1
    have hmin_eq : minpoly F y = minpoly F x :=
      (minpoly.eq_of_irreducible_of_monic hp_irr hy_root hp_monic).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit Ω).mp hmin_eq
    have hσ' : σ x = y := hσ
    rw [← hσ', hfix σ]
  have hcard_le : (p.map (algebraMap F Ω)).roots.card ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hp_irr.separable.map)]
    exact Finset.card_le_one.mpr fun a ha b hb ↦ by
      rw [hroots_eq a (Multiset.mem_toFinset.mp ha), hroots_eq b (Multiset.mem_toFinset.mp hb)]
  have hp_deg1 : p.natDegree = 1 := by
    have := minpoly.natDegree_pos hx_int; rw [← hcard] at this ⊢; omega
  refine ⟨-p.coeff 0, ?_⟩
  have hp_eq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp_deg1.le]
    have h1 : p.coeff 1 = 1 := by rw [← hp_deg1]; exact hp_monic.leadingCoeff
    simp [h1]
  have hx0 : Polynomial.aeval x p = 0 := minpoly.aeval F x
  rw [hp_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hx0
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left hx0).symm

private lemma dvd_of_map_dvd_field {F L : Type*} [Field F] [Field L] [Algebra F L]
    {g f : MvPolynomial (Fin 2) F} (hdvd : g.map (algebraMap F L) ∣ f.map (algebraMap F L)) :
    g ∣ f := by
  classical
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨ℓ, hℓ⟩ := (Algebra.linearMap F L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F L).injective)
  have hℓ_alg (a : F) : ℓ (algebraMap F L a) = a := LinearMap.congr_fun hℓ a
  let q₀ : MvPolynomial (Fin 2) F := ∑ s ∈ q.support, monomial s (ℓ (q.coeff s))
  have hq₀_coeff (s : Fin 2 →₀ ℕ) : q₀.coeff s = ℓ (q.coeff s) := by
    simp only [q₀, coeff_sum, coeff_monomial]
    by_cases hs : s ∈ q.support
    · rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; simp [hts]
      · intro h; exact (h hs).elim
    · rw [Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun h ↦
        False.elim (by subst h; exact hs ht)]
      rw [notMem_support_iff.mp hs, map_zero]
  refine ⟨q₀, ?_⟩
  ext u
  have hq_u := congrArg (fun p : MvPolynomial (Fin 2) L ↦ p.coeff u) hq
  rw [coeff_map, coeff_mul] at hq_u
  rw [coeff_mul, ← hℓ_alg (f.coeff u), hq_u, map_sum]
  exact Finset.sum_congr rfl fun ab _ ↦ by
    rw [hq₀_coeff, coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul]

private lemma exists_algEquiv_not_associated {F : Type*} [Field F] [CharZero F]
    {f : MvPolynomial (Fin 2) F} (hf : Irreducible f) (hnot : ¬ f.IsAbsolutelyIrreducible)
    {g : MvPolynomial (Fin 2) (AlgebraicClosure F)}
    (hg_irr : Irreducible g) (hg_dvd : g ∣ f.map (algebraMap F (AlgebraicClosure F))) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ¬ Associated g (g.map σ.toRingHom) := by
  classical
  let Ω := AlgebraicClosure F
  let ι : F →+* Ω := algebraMap F Ω
  by_contra hall; push Not at hall
  obtain ⟨s₀, hs₀⟩ := support_nonempty.mpr hg_irr.ne_zero
  have hs₀_ne : g.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀
  let g₁ : MvPolynomial (Fin 2) Ω := C (g.coeff s₀)⁻¹ * g
  have hunit_c : IsUnit (C (g.coeff s₀)⁻¹ : MvPolynomial (Fin 2) Ω) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hs₀_ne)).map C
  have hg₁_assoc : Associated g₁ g :=
    ⟨hunit_c.unit⁻¹, by
      have hmul : C (g.coeff s₀)⁻¹ * ((hunit_c.unit⁻¹ : (MvPolynomial (Fin 2) Ω)ˣ) :
          MvPolynomial (Fin 2) Ω) = 1 := hunit_c.unit.mul_inv
      calc
        g₁ * ((hunit_c.unit⁻¹ : (MvPolynomial (Fin 2) Ω)ˣ) : MvPolynomial (Fin 2) Ω) =
            (C (g.coeff s₀)⁻¹ * ((hunit_c.unit⁻¹ : (MvPolynomial (Fin 2) Ω)ˣ) :
              MvPolynomial (Fin 2) Ω)) * g := by simp only [g₁]; ring
        _ = g := by rw [hmul, one_mul]⟩
  have hg₁_irr : Irreducible g₁ := hg₁_assoc.symm.irreducible hg_irr
  have hg₁_s₀ : g₁.coeff s₀ = 1 := by simp [g₁, inv_mul_cancel₀ hs₀_ne]
  have hg₁_fix (σ : Ω ≃ₐ[F] Ω) : g₁.map σ.toRingHom = g₁ := by
    have hass : Associated g₁ (g₁.map σ.toRingHom) := by
      refine hg₁_assoc.trans ((hall σ).trans ?_)
      obtain ⟨u, hu⟩ := hg₁_assoc.symm
      refine ⟨(u.isUnit.map (map σ.toRingHom)).unit, ?_⟩
      change g.map σ.toRingHom * (u : MvPolynomial (Fin 2) Ω).map σ.toRingHom = g₁.map σ.toRingHom
      rw [← map_mul, hu]
    obtain ⟨u, hu⟩ := hass
    have hu_eq : (u : MvPolynomial (Fin 2) Ω) = C ((u : MvPolynomial (Fin 2) Ω).coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp
        ((isUnit_iff_totalDegree_eq_zero u.isUnit.ne_zero).mp u.isUnit)
    have hc_eq : (u : MvPolynomial (Fin 2) Ω).coeff 0 = 1 := by
      have h1 := congrArg (fun p : MvPolynomial (Fin 2) Ω ↦ p.coeff s₀) hu
      rwa [hu_eq, mul_comm, coeff_C_mul, coeff_map, hg₁_s₀, mul_one, map_one] at h1
    rw [← hu, hu_eq, hc_eq, map_one, mul_one]
  have hcoeff_range (s : Fin 2 →₀ ℕ) : g₁.coeff s ∈ Set.range ι :=
    mem_range_algebraMap_of_forall_algEquiv_eq (g₁.coeff s) fun σ ↦ by
      have h := congrArg (fun p : MvPolynomial (Fin 2) Ω ↦ p.coeff s) (hg₁_fix σ)
      rwa [coeff_map] at h
  choose c₀ hc₀ using hcoeff_range
  let g₀ : MvPolynomial (Fin 2) F := ∑ s ∈ g₁.support, monomial s (c₀ s)
  have hg₀_map : g₀.map ι = g₁ := by
    ext s
    rw [coeff_map, coeff_sum]
    simp only [coeff_monomial]
    by_cases hs : s ∈ g₁.support
    · rw [Finset.sum_eq_single s]
      · simp [hc₀ s]
      · intro t _ hts; simp [hts]
      · intro h; exact (h hs).elim
    · rw [Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun h ↦
        False.elim (by subst h; exact hs ht), map_zero]
      exact (notMem_support_iff.mp hs).symm
  obtain ⟨q, hq⟩ := dvd_of_map_dvd_field (L := Ω) (hg₀_map.symm ▸ hg₁_assoc.dvd.trans hg_dvd)
  rcases hf.isUnit_or_isUnit hq with hu | hu
  · exact hg₁_irr.not_isUnit (hg₀_map ▸ hu.map (map ι))
  · apply hnot
    rw [isAbsolutelyIrreducible_iff]
    have hass : Associated g₁ (f.map ι) :=
      ⟨(hu.map (map ι)).unit, by rw [hq, map_mul, hg₀_map]; rfl⟩
    exact hass.irreducible hg₁_irr

private lemma isRelPrime_of_irreducible_not_associated {α : Type*} [CommRing α]
    {a b : α} (ha : Irreducible a) (hb : Irreducible b) (hnot : ¬ Associated a b) :
    _root_.IsRelPrime a b := by
  intro d hda hdb
  by_contra hd_nu
  obtain ⟨u, hu⟩ := hda
  rcases ha.isUnit_or_isUnit hu with h | h
  · exact hd_nu h
  · have had : Associated a d := ⟨h.unit⁻¹, by rw [hu, mul_assoc]; simp⟩
    obtain ⟨v, hv⟩ := had.dvd.trans hdb
    rcases hb.isUnit_or_isUnit hv with h' | h'
    · exact ha.not_isUnit h'
    · exact hnot ⟨h'.unit, hv.symm⟩

private lemma multiset_sum_sq_le_sq_sum {α : Type*} (L : Multiset α) (w : α → ℕ) :
    (L.map fun a ↦ w a ^ 2).sum ≤ (L.map w).sum ^ 2 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have : w a ^ 2 + (s.map w).sum ^ 2 ≤ (w a + (s.map w).sum) ^ 2 := by rw [add_sq]; omega
    omega

private lemma totalDegree_multiset_prod_of_ne_zero {Ω : Type*} [Field Ω]
    (L : Multiset (MvPolynomial (Fin 2) Ω)) (hL : ∀ g ∈ L, g ≠ 0) :
    L.prod.totalDegree = (L.map MvPolynomial.totalDegree).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have hs : ∀ g ∈ s, g ≠ 0 := fun g hg ↦ hL g (Multiset.mem_cons_of_mem hg)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      totalDegree_mul_of_isDomain (hL a (Multiset.mem_cons_self a s))
        (Multiset.prod_ne_zero fun h0 ↦ hs 0 h0 rfl), ih hs]

private lemma natCard_eq_toFinset_card {α : Type*} {s : Set α} (hs : s.Finite) :
    Nat.card s = hs.toFinset.card := by
  let _ : Fintype s := hs.fintype
  rw [Nat.card_eq_fintype_card, hs.card_toFinset]

private lemma finite_and_natCard_affineZeros_le_sq {F : Type*} [Field F] [CharZero F]
    {f : MvPolynomial (Fin 2) F} (hf : Irreducible f) (hnot : ¬ f.IsAbsolutelyIrreducible) :
    {x : Fin 2 → F | eval x f = 0}.Finite ∧
      Nat.card {x : Fin 2 → F // eval x f = 0} ≤ f.totalDegree ^ 2 := by
  classical
  let Ω := AlgebraicClosure F
  let ι : F →+* Ω := algebraMap F Ω
  let fΩ : MvPolynomial (Fin 2) Ω := f.map ι
  have hfΩ_ne : fΩ ≠ 0 := fun h0 ↦
    hf.ne_zero (map_injective ι ι.injective (by simpa [fΩ] using h0))
  obtain ⟨L, hL_prime, hL_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors fΩ hfΩ_ne
  have hL_irr (g : MvPolynomial (Fin 2) Ω) (hg : g ∈ L) : Irreducible g :=
    (hL_prime g hg).irreducible
  have hσ_ex (g : MvPolynomial (Fin 2) Ω) (hg : g ∈ L) :
      ∃ σ : Ω ≃ₐ[F] Ω, ¬ Associated g (g.map σ.toRingHom) :=
    exists_algEquiv_not_associated hf hnot (hL_irr g hg) ((Multiset.dvd_prod hg).trans hL_assoc.dvd)
  let Zg (g : MvPolynomial (Fin 2) Ω) (σ : Ω ≃ₐ[F] Ω) : Set (Fin 2 → F) :=
    {x : Fin 2 → F | eval (ι ∘ x) g = 0 ∧ eval (ι ∘ x) (g.map σ.toRingHom) = 0}
  have hZg_bound (g : MvPolynomial (Fin 2) Ω) (hg : g ∈ L) (σ : Ω ≃ₐ[F] Ω)
      (hσ : ¬ Associated g (g.map σ.toRingHom)) :
      (Zg g σ).Finite ∧ Nat.card (Zg g σ) ≤ g.totalDegree ^ 2 := by
    have hgσ_irr : Irreducible (g.map σ.toRingHom) :=
      (MulEquiv.irreducible_iff (MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv).toMulEquiv).mpr
        (hL_irr g hg)
    have hrel := isRelPrime_of_irreducible_not_associated (hL_irr g hg) hgσ_irr hσ
    have hfin_Ω := MvPolynomial.IsRelPrime.finite_commonAffineZeros Ω hrel
    have hcard_Ω := MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le Ω hrel
    rw [totalDegree_map_eq σ.injective g, ← sq] at hcard_Ω
    let emb : (Fin 2 → F) → (Fin 2 → Ω) := fun x ↦ ι ∘ x
    have hemb_inj : Function.Injective emb := fun x y hxy ↦
      funext fun i ↦ ι.injective (congrFun hxy i)
    have hsub : emb '' Zg g σ ⊆
        {y : Fin 2 → Ω | aeval y g = 0 ∧ aeval y (g.map σ.toRingHom) = 0} := by
      rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨by simpa [aeval_eq_eval] using hx1, by simpa [aeval_eq_eval] using hx2⟩
    refine ⟨(hfin_Ω.subset hsub).of_finite_image hemb_inj.injOn, ?_⟩
    let _ : Finite {y : Fin 2 → Ω // aeval y g = 0 ∧ aeval y (g.map σ.toRingHom) = 0} :=
      hfin_Ω.to_subtype
    exact (Nat.card_le_card_of_injective
      (fun x : Zg g σ ↦ ⟨emb x.1, hsub ⟨x.1, x.2, rfl⟩⟩)
      (fun _ _ hab ↦ Subtype.ext (hemb_inj (congrArg Subtype.val hab)))).trans hcard_Ω
  choose σOf hσOf using hσ_ex
  let U : Finset (MvPolynomial (Fin 2) Ω) := L.toFinset
  let Zof (g : MvPolynomial (Fin 2) Ω) : Set (Fin 2 → F) :=
    if hg : g ∈ L then Zg g (σOf g hg) else ∅
  have hZof_pos (g : MvPolynomial (Fin 2) Ω) (hg : g ∈ L) : Zof g = Zg g (σOf g hg) := by
    simp only [Zof, hg]; rfl
  have hcover : {x : Fin 2 → F | eval x f = 0} ⊆ ⋃ g ∈ U, Zof g := by
    intro x hx
    have hfΩ_x : eval (ι ∘ x) fΩ = 0 := by
      have hev : eval (ι ∘ x) fΩ = ι (eval x f) := by
        rw [eval_map]; exact (hom_eval₂ f (RingHom.id F) ι x).symm
      rw [hev, hx, map_zero]
    have hprod_x : eval (ι ∘ x) L.prod = 0 := by
      obtain ⟨u, hu⟩ := hL_assoc
      have hu_eq := totalDegree_eq_zero_iff_eq_C.mp
        ((isUnit_iff_totalDegree_eq_zero u.isUnit.ne_zero).mp u.isUnit)
      have hu_ne : eval (ι ∘ x) (u : MvPolynomial (Fin 2) Ω) ≠ 0 := by
        rw [hu_eq, eval_C]
        exact fun hc0 ↦ u.isUnit.ne_zero (by rw [hu_eq, hc0, map_zero])
      have hmul := congrArg (eval (ι ∘ x)) hu
      rw [map_mul, hfΩ_x] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right hu_ne
    obtain ⟨g, hg, hgx⟩ : ∃ g ∈ L, eval (ι ∘ x) g = 0 := by
      simpa [map_multiset_prod] using hprod_x
    refine Set.mem_biUnion (Multiset.mem_toFinset.mpr hg) ?_
    rw [hZof_pos g hg]
    refine ⟨hgx, ?_⟩
    have hσ_eval (p : MvPolynomial (Fin 2) Ω) :
        eval (ι ∘ x) (p.map (σOf g hg).toRingHom) = σOf g hg (eval (ι ∘ x) p) := by
      rw [eval_map]
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => rw [eval₂_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [eval₂_mul, eval₂_X, map_mul, eval_X, map_mul, ha]
        congr 1; exact ((σOf g hg).commutes (x i)).symm
    rw [hσ_eval g, hgx, map_zero]
  have hfin_each (g : MvPolynomial (Fin 2) Ω) : (Zof g).Finite := by
    by_cases hg : g ∈ L
    · rw [hZof_pos g hg]; exact (hZg_bound g hg (σOf g hg) (hσOf g hg)).1
    · rw [show Zof g = ∅ by simp only [Zof]; exact dite_eq_right_iff.mpr fun h ↦ (hg h).elim]
      exact Set.finite_empty
  have hfin : {x : Fin 2 → F | eval x f = 0}.Finite :=
    (U.finite_toSet.biUnion fun g _ ↦ hfin_each g).subset hcover
  refine ⟨hfin, ?_⟩
  change Nat.card {x : Fin 2 → F | eval x f = 0} ≤ f.totalDegree ^ 2
  rw [natCard_eq_toFinset_card hfin]
  have hsub_fin : hfin.toFinset ⊆ U.biUnion fun g ↦ (hfin_each g).toFinset := fun x hx ↦ by
    obtain ⟨g, hgU, hxg⟩ := Set.mem_iUnion₂.mp (hcover (hfin.mem_toFinset.mp hx))
    exact Finset.mem_biUnion.mpr ⟨g, hgU, (hfin_each g).mem_toFinset.mpr hxg⟩
  have hcard_each (g : MvPolynomial (Fin 2) Ω) (hgU : g ∈ U) :
      (hfin_each g).toFinset.card ≤ g.totalDegree ^ 2 := by
    have hg : g ∈ L := Multiset.mem_toFinset.mp hgU
    rw [← natCard_eq_toFinset_card (hfin_each g), hZof_pos g hg]
    exact (hZg_bound g hg (σOf g hg) (hσOf g hg)).2
  have hsum_toFinset : ∑ g ∈ U, g.totalDegree ^ 2 ≤ (L.map fun g ↦ g.totalDegree ^ 2).sum := by
    obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le L)
    change (U.val.map fun g ↦ g.totalDegree ^ 2).sum ≤ _
    rw [hR, Multiset.map_add, Multiset.sum_add]
    exact Nat.le_add_right _ _
  have hdeg_L : (L.map MvPolynomial.totalDegree).sum = f.totalDegree := by
    rw [← totalDegree_multiset_prod_of_ne_zero L (fun g hg ↦ (hL_irr g hg).ne_zero)]
    obtain ⟨u, hu⟩ := hL_assoc
    have hu_tot0 := (isUnit_iff_totalDegree_eq_zero u.isUnit.ne_zero).mp u.isUnit
    have hprod_ne : L.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ (hL_irr 0 h0).ne_zero rfl
    rw [← totalDegree_map_eq ι.injective f, show f.map ι = fΩ from rfl, ← hu,
      totalDegree_mul_of_isDomain hprod_ne u.isUnit.ne_zero, hu_tot0, add_zero]
  calc
    hfin.toFinset.card ≤ (U.biUnion fun g ↦ (hfin_each g).toFinset).card :=
      Finset.card_le_card hsub_fin
    _ ≤ ∑ g ∈ U, (hfin_each g).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ g ∈ U, g.totalDegree ^ 2 := Finset.sum_le_sum hcard_each
    _ ≤ (L.map fun g ↦ g.totalDegree ^ 2).sum := hsum_toFinset
    _ ≤ (L.map MvPolynomial.totalDegree).sum ^ 2 := multiset_sum_sq_le_sq_sum L _
    _ = f.totalDegree ^ 2 := by rw [hdeg_L]

/-- **Bézout finiteness for non-absolutely-irreducible plane curves.** Over any field `F` of
characteristic zero, an irreducible polynomial `f ∈ F[X₀, X₁]` that is not absolutely irreducible
has only finitely many `F`-rational affine zeros. -/
theorem finite_affineZeros_of_irreducible_not_isAbsolutelyIrreducible
    {F : Type*} [Field F] [CharZero F] {f : MvPolynomial (Fin 2) F}
    (hf : Irreducible f) (hnot : ¬ f.IsAbsolutelyIrreducible) :
    {x : Fin 2 → F | eval x f = 0}.Finite :=
  (finite_and_natCard_affineZeros_le_sq hf hnot).1

/-- **Bézout `d²` rational-zero bound for non-absolutely-irreducible plane curves.** Over any field
`F` of characteristic zero, an irreducible polynomial `f ∈ F[X₀, X₁]` that is not absolutely
irreducible has at most `f.totalDegree ^ 2` affine zeros in `F²`. -/
theorem natCard_affineZeros_le_sq_of_irreducible_not_isAbsolutelyIrreducible
    {F : Type*} [Field F] [CharZero F] {f : MvPolynomial (Fin 2) F}
    (hf : Irreducible f) (hnot : ¬ f.IsAbsolutelyIrreducible) :
    Nat.card {x : Fin 2 → F // eval x f = 0} ≤ f.totalDegree ^ 2 :=
  (finite_and_natCard_affineZeros_le_sq hf hnot).2

end NonAbsIrredBezout

/-! ### 4. Concrete nontrivial witnesses over `ℚ` -/

section Witnesses

private lemma equivMvPolynomial_C_eq_aeval {K : Type*} [Field K] (r : Polynomial K) :
    (Polynomial.Bivariate.equivMvPolynomial K) (Polynomial.C r) = Polynomial.aeval (X 0) r := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial, algebraMap_eq]

private lemma irreducible_bivariate_Y_sq_add_C {K : Type*} [Field K]
    {q : Polynomial K} (hq : ∀ r : Polynomial K, r ^ 2 ≠ -q) :
    Irreducible (X 1 ^ 2 + Polynomial.aeval (X 0) q : MvPolynomial (Fin 2) K) := by
  let P : Polynomial (Polynomial K) := Polynomial.X ^ 2 + Polynomial.C q
  have hP_eq :
      (Polynomial.Bivariate.equivMvPolynomial K).symm (X 1 ^ 2 + Polynomial.aeval (X 0) q) = P := by
    apply (Polynomial.Bivariate.equivMvPolynomial K).injective
    rw [AlgEquiv.apply_symm_apply]; simp [P, equivMvPolynomial_C_eq_aeval]
  rw [← MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial K).symm.toMulEquiv]
  change Irreducible ((Polynomial.Bivariate.equivMvPolynomial K).symm _); rw [hP_eq]
  have hP_monic : P.Monic :=
    Polynomial.monic_X_pow_add ((Polynomial.degree_C_le).trans_lt (by norm_num))
  have hP_deg : P.natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hP_monic.ne_zero)
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hP_monic.ne_zero)
  have hdeg_add : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hP_deg]
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab, hP_monic.leadingCoeff]
  rcases Nat.eq_zero_or_pos a.natDegree with ha0 | _
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
    have hlc' : a.coeff 0 * b.leadingCoeff = 1 := by rwa [Polynomial.leadingCoeff, ha0] at hlc
    exact (isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc'⟩).map Polynomial.C
  · rcases Nat.eq_zero_or_pos b.natDegree with hb0 | _
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
      have hb_lc : b.leadingCoeff = b.coeff 0 := by rw [Polynomial.leadingCoeff, hb0]
      exact (isUnit_iff_exists_inv'.mpr ⟨a.leadingCoeff, hb_lc ▸ hlc⟩).map Polynomial.C
    · exfalso
      have ⟨ha1, hb1⟩ : a.natDegree = 1 ∧ b.natDegree = 1 := by omega
      have ha_form : a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) := by
        rw [Polynomial.leadingCoeff, ha1]; exact Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le
      have hb_form : b = Polynomial.C b.leadingCoeff * Polynomial.X + Polynomial.C (b.coeff 0) := by
        rw [Polynomial.leadingCoeff, hb1]; exact Polynomial.eq_X_add_C_of_natDegree_le_one hb1.le
      have hc1 : a.leadingCoeff * b.coeff 0 + a.coeff 0 * b.leadingCoeff = 0 := by
        have h := congrArg (fun p : Polynomial (Polynomial K) ↦ p.coeff 1) hab
        rw [ha_form, hb_form] at h
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
          Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton] at h
        simpa [add_comm] using h.symm
      have hc0 : a.coeff 0 * b.coeff 0 = q := by
        have h := congrArg (fun p : Polynomial (Polynomial K) ↦ p.coeff 0) hab
        rw [ha_form, hb_form] at h
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
          Polynomial.mul_coeff_zero] at h
        simpa using h.symm
      refine hq (b.leadingCoeff * a.coeff 0) ?_
      calc (b.leadingCoeff * a.coeff 0) ^ 2
          = (b.leadingCoeff * a.coeff 0) * (-(a.leadingCoeff * b.coeff 0)) := by
            rw [sq]; congr 1; linear_combination hc1
        _ = -((a.leadingCoeff * b.leadingCoeff) * (a.coeff 0 * b.coeff 0)) := by ring
        _ = -q := by rw [hlc, one_mul, hc0]

/-- The unit circle polynomial `X₀² + X₁² - 1 ∈ ℚ[X₀, X₁]` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_X_zero_sq_add_X_one_sq_sub_one :
    (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℚ).IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_iff]
  let Ω := AlgebraicClosure ℚ
  have hform : (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℚ).map (algebraMap ℚ Ω) =
      X 1 ^ 2 + Polynomial.aeval (X 0) (Polynomial.X ^ 2 - 1 : Polynomial Ω) := by simp; ring
  rw [hform]
  refine irreducible_bivariate_Y_sq_add_C fun r hr ↦ ?_
  have hr2 : r ^ 2 = 1 - Polynomial.X ^ 2 := by simpa using hr
  have hdeg2 : (1 - Polynomial.X ^ 2 : Polynomial Ω).natDegree = 2 := by
    rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hr_deg : r.natDegree = 1 := by
    have h1 := congrArg Polynomial.natDegree hr2; rw [Polynomial.natDegree_pow, hdeg2] at h1; omega
  have hderiv : 2 * r * r.derivative = -(2 * Polynomial.X) := by
    have h := congrArg Polynomial.derivative hr2
    simp only [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, Nat.cast_ofNat, mul_one, zero_sub, map_ofNat] at h
    simpa [mul_assoc] using h
  have hprod : r * r.derivative = -Polynomial.X := by
    apply mul_left_cancel₀ (a := (2 : Polynomial Ω)) (fun h0 ↦ by
      have := congrArg (fun p : Polynomial Ω ↦ p.coeff 0) h0; norm_num at this)
    linear_combination hderiv
  have hr0_ne : r.eval 0 ≠ 0 := fun h0 ↦ by
    have h := congrArg (Polynomial.eval 0) hr2; simp [h0] at h
  have hd0 : r.derivative.eval 0 = 0 := by
    have h := congrArg (Polynomial.eval 0) hprod
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X, neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hr0_ne
  have hd_const : r.derivative = Polynomial.C (r.coeff 1) := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hr_deg.le]; simp
  rw [hd_const, Polynomial.eval_C] at hd0
  have hlc : r.coeff 1 ≠ 0 := by
    rw [← hr_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hr_deg; omega
  exact hlc hd0

/-- The Ruppert PDE space of `X₀² + X₁² - 1 ∈ ℚ[X₀, X₁]` has dimension `1`. -/
theorem finrank_ruppertSpace_X_zero_sq_add_X_one_sq_sub_one :
    Module.finrank ℚ (RuppertSpace (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℚ)) = 1 :=
  finrank_ruppertSpace_eq_one_of_isAbsolutelyIrreducible
    isAbsolutelyIrreducible_X_zero_sq_add_X_one_sq_sub_one

/-- The polynomial `X₀² + X₁² ∈ ℚ[X₀, X₁]` is irreducible over `ℚ`. -/
theorem irreducible_X_zero_sq_add_X_one_sq :
    Irreducible (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
  have hform : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) =
      X 1 ^ 2 + Polynomial.aeval (X 0) (Polynomial.X ^ 2 : Polynomial ℚ) := by simp [add_comm]
  rw [hform]
  refine irreducible_bivariate_Y_sq_add_C fun r hr ↦ ?_
  have h1 := congrArg (Polynomial.eval (1 : ℚ)) hr
  simp only [Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, one_pow] at h1
  nlinarith [sq_nonneg (r.eval 1)]

/-- The polynomial `X₀² + X₁² ∈ ℚ[X₀, X₁]` is not absolutely irreducible. -/
theorem not_isAbsolutelyIrreducible_X_zero_sq_add_X_one_sq :
    ¬ (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_iff]
  let Ω := AlgebraicClosure ℚ
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial Ω).degree ≠ 0 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial Ω) hdeg
  have hi2 : i ^ 2 = -1 := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hi
    linear_combination hi
  have hfac : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).map (algebraMap ℚ Ω) =
      (X 0 + C i * X 1) * (X 0 - C i * X 1) := by
    simp only [map_add, map_pow, map_X]
    calc (X 0 : MvPolynomial (Fin 2) Ω) ^ 2 + X 1 ^ 2
        = X 0 ^ 2 - C (i ^ 2) * X 1 ^ 2 := by rw [hi2, map_neg, map_one]; ring
      _ = (X 0 + C i * X 1) * (X 0 - C i * X 1) := by rw [map_pow]; ring
  intro hirr
  have hnu (c : Ω) : ¬ IsUnit (X 0 + C c * X 1 : MvPolynomial (Fin 2) Ω) := fun hu ↦ by
    have h0 := (isUnit_iff_totalDegree_eq_zero hu.ne_zero).mp hu
    have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := fun h ↦ by
      have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    have hcoeff : (X 0 + C c * X 1 : MvPolynomial (Fin 2) Ω).coeff (Finsupp.single 0 1) = 1 := by
      simp [coeff_X, coeff_C_mul, hne]
    have hle := le_totalDegree (mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
    simp [Finsupp.sum_single_index] at hle; omega
  exact (hirr.isUnit_or_isUnit hfac).elim (hnu i) fun h ↦
    hnu (-i) (by simpa [sub_eq_add_neg] using h)

/-- By the Bézout bound for non-absolutely-irreducible plane curves, `X₀² + X₁² = 0` has at most
`4` rational affine solutions in `ℚ²`. -/
theorem natCard_affineZeros_X_zero_sq_add_X_one_sq_le :
    Nat.card {x : Fin 2 → ℚ // eval x (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) = 0} ≤ 4 := by
  have h := natCard_affineZeros_le_sq_of_irreducible_not_isAbsolutelyIrreducible
    irreducible_X_zero_sq_add_X_one_sq not_isAbsolutelyIrreducible_X_zero_sq_add_X_one_sq
  have hdeg : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le ((totalDegree_pow _ _).trans (by simp))
      ((totalDegree_pow _ _).trans (by simp)))
  exact h.trans (by nlinarith)

end Witnesses

end MvPolynomial
