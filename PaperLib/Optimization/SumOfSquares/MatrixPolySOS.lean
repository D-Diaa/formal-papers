module

public import PaperLib.Optimization.SumOfSquares.GramMatrix

import PaperLib.Optimization.SumOfSquares.HermitianPolyFactor
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Univariate Polynomial Matrix SOS Factorizations and Bidegree `(m, 2)` Multivariate SOS

This module proves the Djoković (1976) and Choi–Lam–Reznick (1980, Section 7) univariate symmetric
polynomial matrix SOS factorization theorem and the Choi–Lam–Reznick bidegree `(m, 2)` multivariate
polynomial sum-of-squares theorem:

1. **Djoković–Choi–Lam–Reznick Univariate Symmetric Polynomial Matrix SOS Theorem**:
   - Every symmetric univariate polynomial matrix `M : Matrix (Fin n) (Fin n) ℝ[X]` satisfying
     `∀ t : ℝ, (M.map (Polynomial.eval t)).PosSemidef` factors as `M = Vᵀ * V` for some
     `V : Matrix (Fin (2 * n)) (Fin n) ℝ[X]` with columnwise half-degree bound
     `2 * (V k j).natDegree ≤ (M j j).natDegree`
     (`exists_transpose_mul_self_of_posSemidef_eval`), plus the existential row-count form
     `exists_fin_transpose_mul_self_of_posSemidef_eval`.
   - Derived from `HermitianPolyFactor.exists_matPolyStar_mul_self_of_posDef_eval` on `M + ε I`,
     Vandermonde coefficient norm equivalence on bounded-degree polynomials, and Bolzano–Weierstrass
     sequential compactness.

2. **Choi–Lam–Reznick Bidegree `(m, 2)` Multivariate Polynomial SOS Theorem**:
   - Every nonnegative polynomial `f : MvPolynomial (Option (Fin r)) ℝ` (where `none` represents
     `Y₁` of degree `≤ m` and `some j` represents `Y₂ⱼ` of total degree `≤ 2`) decomposes as a sum
     of `2 * (r + 1)` squares of polynomials of `Y₁`-degree `≤ m / 2` and `Y₂`-degree `≤ 1`
     (`exists_sos_of_deg_y2_le_two`), hence satisfies `IsBoundedDegreeSOS (m / 2 + 1) f`
     (`isBoundedDegreeSOS_of_deg_y2_le_two`) and `IsSumSq f` (`isSumSq_of_deg_y2_le_two`).

3. **Positive and Negative `2 × 2` Witnesses**:
   - Positive witness `witnessPosMat = [[X^2 + 1, X], [X, X^2 + 1]]`
     (`posSemidef_eval_witnessPosMat`, `exists_transpose_mul_self_witnessPosMat`).
   - Negative witness `witnessNegMat = [[X^2 - 1, 0], [0, 1]]`
     (`not_exists_transpose_mul_self_witnessNegMat`).

## Main declarations

- `Optimization.SumOfSquares.exists_transpose_mul_self_of_posSemidef_eval`,
  `Optimization.SumOfSquares.exists_fin_transpose_mul_self_of_posSemidef_eval`.
- `Optimization.SumOfSquares.exists_sos_of_deg_y2_le_two`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_of_deg_y2_le_two`,
  `Optimization.SumOfSquares.isSumSq_of_deg_y2_le_two`.
- `Optimization.SumOfSquares.witnessPosMat`,
  `Optimization.SumOfSquares.witnessPosMat_isSymm`,
  `Optimization.SumOfSquares.posSemidef_eval_witnessPosMat`,
  `Optimization.SumOfSquares.exists_transpose_mul_self_witnessPosMat`,
  `Optimization.SumOfSquares.witnessNegMat`,
  `Optimization.SumOfSquares.not_exists_transpose_mul_self_witnessNegMat`.
-/

@[expose] public section

open Polynomial
open scoped Matrix ComplexOrder

namespace Optimization.SumOfSquares

section DjokovicRealMatrixSOS

open Filter Topology

private lemma tendsto_sum_finset {ι α M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] {l : Filter α} {s : Finset ι} {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private noncomputable def polyRe (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), monomial k (p.coeff k).re

private noncomputable def polyIm (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), monomial k (p.coeff k).im

private lemma coeff_polyRe (p : ℂ[X]) (k : ℕ) : (polyRe p).coeff k = (p.coeff k).re := by
  rw [polyRe]
  have hcs : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
      (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]
  rw [hcs]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range_succ_iff, not_le] at hk
    rw [coeff_eq_zero_of_natDegree_lt hk, Complex.zero_re]

private lemma coeff_polyIm (p : ℂ[X]) (k : ℕ) : (polyIm p).coeff k = (p.coeff k).im := by
  rw [polyIm]
  have hcs : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
      (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]
  rw [hcs]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range_succ_iff, not_le] at hk
    rw [coeff_eq_zero_of_natDegree_lt hk, Complex.zero_im]

private lemma polyRe_add_I_polyIm (p : ℂ[X]) :
    (polyRe p).map Complex.ofRealHom + C Complex.I * (polyIm p).map Complex.ofRealHom = p := by
  ext k
  rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, coeff_polyRe, coeff_polyIm]
  change ((p.coeff k).re : ℂ) + Complex.I * ((p.coeff k).im : ℂ) = p.coeff k
  rw [mul_comm Complex.I, Complex.re_add_im]

private lemma coeff_re_polyStar_mul (p q : ℂ[X]) (k : ℕ) :
    ((polyStar p * q).coeff k).re =
      (polyRe p * polyRe q + polyIm p * polyIm q).coeff k := by
  rw [coeff_mul, coeff_add, coeff_mul, coeff_mul]
  have hre_sum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ),
      (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re :=
    fun s f ↦ map_sum Complex.reAddGroupHom f s
  rw [hre_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_polyStar, coeff_polyRe, coeff_polyRe, coeff_polyIm, coeff_polyIm]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add]

private lemma natDegree_sq_le_of_sum_sq {m : ℕ} (f : Fin m → ℝ[X]) (k : Fin m) :
    2 * (f k).natDegree ≤ (∑ i : Fin m, f i ^ 2).natDegree := by
  by_cases hfk : f k = 0
  · simp [hfk]
  · let D := Finset.univ.sup fun i : Fin m ↦ (f i).natDegree
    have hkD : (f k).natDegree ≤ D :=
      Finset.le_sup (f := fun i ↦ (f i).natDegree) (Finset.mem_univ k)
    suffices hsum_eq : (∑ i : Fin m, f i ^ 2).natDegree = 2 * D by omega
    have hle : (∑ i : Fin m, f i ^ 2).natDegree ≤ 2 * D := by
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i _ ↦ ?_⟩
      have hi : (f i).natDegree ≤ D :=
        Finset.le_sup (f := fun j ↦ (f j).natDegree) (Finset.mem_univ i)
      exact natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hi)
    refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
    have hcoeff_sum : (∑ i : Fin m, f i ^ 2).coeff (2 * D) = ∑ i : Fin m, ((f i).coeff D) ^ 2 := by
      have hcs : ∀ (s : Finset (Fin m)),
          (∑ i ∈ s, f i ^ 2).coeff (2 * D) = ∑ i ∈ s, (f i ^ 2).coeff (2 * D) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]
      rw [hcs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (f i).natDegree ≤ D :=
        Finset.le_sup (f := fun j ↦ (f j).natDegree) (Finset.mem_univ i)
      rw [sq, coeff_mul]
      rw [Finset.sum_eq_single (D, D)]
      · exact (sq _).symm
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        rcases lt_or_gt_of_ne (fun h1 ↦ hne (Prod.ext h1 (by omega))) with hlt | hgt
        · change x.1 < D at hlt
          have hx2 : D < x.2 := by omega
          rw [coeff_eq_zero_of_natDegree_lt (hi.trans_lt hx2), mul_zero]
        · change D < x.1 at hgt
          rw [coeff_eq_zero_of_natDegree_lt (hi.trans_lt hgt), zero_mul]
      · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr (two_mul D).symm))
    rw [hcoeff_sum]
    have hex_nz : ∃ i₀ : Fin m, 0 < ((f i₀).coeff D) ^ 2 := by
      by_cases hD0 : D = 0
      · rw [hD0] at hkD ⊢
        have hk0 : (f k).natDegree = 0 := Nat.eq_zero_of_le_zero hkD
        have hfk_c0 : (f k).coeff 0 ≠ 0 := by
          intro hc0
          exact hfk ((eq_C_of_natDegree_eq_zero hk0).trans (by simp [hc0]))
        exact ⟨k, sq_pos_of_ne_zero hfk_c0⟩
      · obtain ⟨i₀, _, hi₀⟩ :=
          Finset.exists_mem_eq_sup Finset.univ ⟨k, Finset.mem_univ k⟩ (fun i ↦ (f i).natDegree)
        change D = (f i₀).natDegree at hi₀
        have hi₀_ne : f i₀ ≠ 0 := by
          intro h0
          rw [h0, natDegree_zero] at hi₀
          exact hD0 hi₀
        have hc_ne : (f i₀).coeff D ≠ 0 := by
          rw [hi₀, coeff_natDegree]
          exact leadingCoeff_ne_zero.mpr hi₀_ne
        exact ⟨i₀, sq_pos_of_ne_zero hc_ne⟩
    obtain ⟨i₀, hi₀_pos⟩ := hex_nz
    have hle_sum : ((f i₀).coeff D) ^ 2 ≤ ∑ i : Fin m, ((f i).coeff D) ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin m ↦ ((f i).coeff D) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    exact (lt_of_lt_of_le hi₀_pos hle_sum).ne'

private lemma coeff_real_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma exists_transpose_mul_self_of_posDef_eval {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ[X]} (hsymm : M.IsSymm)
    (hpd : ∀ t : ℝ, (M.map (eval t)).PosDef) :
    ∃ V : Matrix (Fin (2 * n)) (Fin n) ℝ[X],
      M = Vᵀ * V ∧ ∀ (k : Fin (2 * n)) (j : Fin n), 2 * (V k j).natDegree ≤ (M j j).natDegree := by
  let MC : Matrix (Fin n) (Fin n) ℂ[X] := M.map (Polynomial.map Complex.ofRealHom)
  have hMC_star : matPolyStar MC = MC := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [MC, matPolyStar_apply, Matrix.map_apply]
    have hji : M j i = M i j := congrFun (congrFun hsymm i) j
    rw [hji]
    ext k
    simp only [coeff_polyStar, coeff_map]
    exact Complex.conj_ofReal _
  have hMC_eval : ∀ t : ℝ, MC.map (eval (t : ℂ)) = (M.map (eval t)).map Complex.ofRealHom := by
    intro t
    refine Matrix.ext fun i j ↦ ?_
    simp only [MC, Matrix.map_apply]
    change eval (Complex.ofRealHom t) ((M i j).map Complex.ofRealHom) = _
    rw [eval_map, eval₂_at_apply]
  have hMC_pd : ∀ t : ℝ, (MC.map (eval (t : ℂ))).PosDef := by
    intro t
    rw [hMC_eval t]
    let At := M.map (eval t)
    have hAt : At.PosDef := hpd t
    have hherm : (At.map Complex.ofRealHom).IsHermitian := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
      have hij : At j i = At i j := by
        have := congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hAt.isHermitian) i) j
        simpa using this
      rw [hij]
      exact Complex.conj_ofReal _
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
    let xr : Fin n → ℝ := fun i ↦ (x i).re
    let xi : Fin n → ℝ := fun i ↦ (x i).im
    have hquad_eq : star x ⬝ᵥ (At.map Complex.ofRealHom).mulVec x =
        ((xr ⬝ᵥ At.mulVec xr + xi ⬝ᵥ At.mulVec xi : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.ofReal_re, dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
          Finset.mul_sum]
        have hre_s : ∀ (f : Fin n → ℂ), (∑ i, f i).re = ∑ i, (f i).re :=
          fun f ↦ map_sum Complex.reAddGroupHom f Finset.univ
        rw [hre_s, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hre_s, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [xr, xi, Complex.ofRealHom_eq_coe, Complex.star_def, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      · rw [Complex.ofReal_im]
        have hself : star (star x ⬝ᵥ (At.map Complex.ofRealHom).mulVec x) =
            star x ⬝ᵥ (At.map Complex.ofRealHom).mulVec x := by
          have hsd : star (star x ⬝ᵥ (At.map Complex.ofRealHom).mulVec x) =
              star ((At.map Complex.ofRealHom).mulVec x) ⬝ᵥ star (star x) := by
            simp only [dotProduct, star_sum, Pi.star_apply, star_mul', mul_comm]
          calc star (star x ⬝ᵥ (At.map Complex.ofRealHom).mulVec x)
              = star ((At.map Complex.ofRealHom).mulVec x) ⬝ᵥ star (star x) := hsd
            _ = star x ⬝ᵥ (At.map Complex.ofRealHom)ᴴ.mulVec x := by
                rw [star_star, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
                  Matrix.vecMul_conjTranspose, star_star]
            _ = star x ⬝ᵥ (At.map Complex.ofRealHom).mulVec x := by rw [hherm.eq]
        exact Complex.conj_eq_iff_im.mp hself
    rw [hquad_eq, Complex.lt_def]
    refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    have hne_or : xr ≠ 0 ∨ xi ≠ 0 := by
      by_contra! hboth
      apply hx
      ext i
      have h1 := congrFun hboth.1 i
      have h2 := congrFun hboth.2 i
      simp only [xr, xi, Pi.zero_apply] at h1 h2
      exact Complex.ext h1 h2
    rcases hne_or with hxr | hxi
    · have hp1 : 0 < xr ⬝ᵥ At.mulVec xr := by simpa using hAt.re_dotProduct_pos hxr
      have hp2 : 0 ≤ xi ⬝ᵥ At.mulVec xi := by simpa using hAt.posSemidef.re_dotProduct_nonneg xi
      linarith
    · have hp1 : 0 ≤ xr ⬝ᵥ At.mulVec xr := by simpa using hAt.posSemidef.re_dotProduct_nonneg xr
      have hp2 : 0 < xi ⬝ᵥ At.mulVec xi := by simpa using hAt.re_dotProduct_pos hxi
      linarith
  obtain ⟨W, hW⟩ := exists_matPolyStar_mul_self_of_posDef_eval hMC_star hMC_pd
  let A : Matrix (Fin n) (Fin n) ℝ[X] := W.map polyRe
  let B : Matrix (Fin n) (Fin n) ℝ[X] := W.map polyIm
  let e : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    (Fin.castOrderIso (two_mul n)).toEquiv.trans finSumFinEquiv.symm
  let V : Matrix (Fin (2 * n)) (Fin n) ℝ[X] :=
    Matrix.of fun k j ↦ Sum.elim (fun i ↦ A i j) (fun i ↦ B i j) (e k)
  have hMV : M = Vᵀ * V := by
    refine Matrix.ext fun i j ↦ ?_
    ext m
    have hMC_ij := congrArg (fun p ↦ (p.coeff m).re) (congrFun (congrFun hW i) j)
    have hlhs : ((MC i j).coeff m).re = (M i j).coeff m := by
      simp only [MC, Matrix.map_apply, coeff_map, Complex.ofRealHom_eq_coe, Complex.ofReal_re]
    rw [hlhs] at hMC_ij
    rw [hMC_ij]
    simp only [Matrix.mul_apply, matPolyStar_apply, Matrix.transpose_apply]
    have hre_sum_n : ∀ (f : Fin n → ℂ), (∑ l, f l).re = ∑ l, (f l).re :=
      fun f ↦ map_sum Complex.reAddGroupHom f Finset.univ
    rw [coeff_sum_finset, hre_sum_n, coeff_real_sum_finset]
    simp_rw [coeff_re_polyStar_mul, coeff_add]
    rw [Finset.sum_add_distrib]
    have hsum_e : ∑ k : Fin (2 * n), (V k i * V k j).coeff m =
        ∑ s : Fin n ⊕ Fin n,
          (Sum.elim (fun l ↦ A l i) (fun l ↦ B l i) s *
            Sum.elim (fun l ↦ A l j) (fun l ↦ B l j) s).coeff m :=
      Fintype.sum_equiv e _ _ fun k ↦ rfl
    rw [hsum_e, Fintype.sum_sum_type]
    rfl
  refine ⟨V, hMV, fun k j ↦ ?_⟩
  have hdiag_eq : M j j = ∑ l : Fin (2 * n), (V l j) ^ 2 := by
    have hjj := congrFun (congrFun hMV j) j
    rw [hjj, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.transpose_apply, sq]
  rw [hdiag_eq]
  exact natDegree_sq_le_of_sum_sq (fun l ↦ V l j) k

private lemma exists_coeff_bound_of_eval_nodes (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℝ[X], p.natDegree ≤ D → ∀ r ∈ Finset.range (D + 1),
      |p.coeff r| ≤ K * ∑ a : Fin (D + 1), |p.eval (a : ℝ)| := by
  let V : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
    Matrix.vandermonde fun a : Fin (D + 1) ↦ (a : ℝ)
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    have hlt : (i : ℝ) < (j : ℝ) := by exact_mod_cast hj
    linarith
  have hV_inv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV_det)
  let K : ℝ := ∑ i : Fin (D + 1), ∑ a : Fin (D + 1), |V⁻¹ i a|
  have hK_nn : 0 ≤ K :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨K, hK_nn, fun p hp r hr ↦ ?_⟩
  rw [Finset.mem_range] at hr
  let r' : Fin (D + 1) := ⟨r, hr⟩
  let c : Fin (D + 1) → ℝ := fun b ↦ p.coeff b
  have hVc : V.mulVec c = fun a : Fin (D + 1) ↦ p.eval (a : ℝ) := by
    ext a
    simp only [V, c, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    have hev : p.eval (a : ℝ) = (evalRingHom (a : ℝ)) p := rfl
    rw [hev]
    conv_rhs => rw [p.as_sum_range' (D + 1) (Nat.lt_succ_of_le hp)]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change _ = eval (a : ℝ) (monomial b (p.coeff b))
    rw [eval_monomial, mul_comm]
  have hc_eq : c = V⁻¹.mulVec (fun a : Fin (D + 1) ↦ p.eval (a : ℝ)) := by
    rw [← hVc, Matrix.mulVec_mulVec, hV_inv, Matrix.one_mulVec]
  have hr_eq : p.coeff r = ∑ a : Fin (D + 1), V⁻¹ r' a * p.eval (a : ℝ) :=
    congrFun hc_eq r'
  rw [hr_eq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : |V⁻¹ r' a| ≤ ∑ b : Fin (D + 1), |V⁻¹ r' b| :=
    Finset.single_le_sum (f := fun b : Fin (D + 1) ↦ |V⁻¹ r' b|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
  exact h1.trans <|
    Finset.single_le_sum (f := fun i : Fin (D + 1) ↦ ∑ b : Fin (D + 1), |V⁻¹ i b|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r')

/-- **Djoković (1976) / Choi–Lam–Reznick (1980) Univariate Symmetric Polynomial Matrix SOS
Theorem**: every symmetric polynomial matrix `M : Matrix (Fin n) (Fin n) ℝ[X]` that evaluates to a
positive semidefinite real matrix at every `t : ℝ` factors as `M = Vᵀ * V` for some
`V : Matrix (Fin (2 * n)) (Fin n) ℝ[X]` satisfying the columnwise degree bound
`∀ k j, 2 * (V k j).natDegree ≤ (M j j).natDegree`. -/
theorem exists_transpose_mul_self_of_posSemidef_eval {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ[X]} (hsymm : M.IsSymm)
    (hpsd : ∀ t : ℝ, (M.map (eval t)).PosSemidef) :
    ∃ V : Matrix (Fin (2 * n)) (Fin n) ℝ[X],
      M = Vᵀ * V ∧ ∀ (k : Fin (2 * n)) (j : Fin n), 2 * (V k j).natDegree ≤ (M j j).natDegree := by
  -- Perturb M_m := M + C (1 / (m + 1)) • 1
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by dsimp [ε]; positivity
  have hε_le_one : ∀ m : ℕ, ε m ≤ 1 := fun m ↦ by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    linarith
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h1.congr fun m ↦ (one_div _).symm
  let M_seq : ℕ → Matrix (Fin n) (Fin n) ℝ[X] :=
    fun m ↦ M + Matrix.diagonal fun _ ↦ C (ε m)
  have hM_seq_symm : ∀ m, (M_seq m).IsSymm := by
    intro m
    refine Matrix.ext fun i j ↦ ?_
    simp only [M_seq, Matrix.transpose_apply, Matrix.add_apply]
    have hij := congrFun (congrFun hsymm i) j
    simp only [Matrix.transpose_apply] at hij
    by_cases heq : i = j
    · subst i; rw [hij]
    · simp [hij, Matrix.diagonal_apply_ne _ heq, Matrix.diagonal_apply_ne _ (Ne.symm heq)]
  have hM_seq_pd : ∀ m (t : ℝ), ((M_seq m).map (eval t)).PosDef := by
    intro m t
    have hmap : (M_seq m).map (eval t) = ε m • (1 : Matrix (Fin n) (Fin n) ℝ) + M.map (eval t) := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst i; simp [M_seq, add_comm]
      · simp [M_seq, hij]
    rw [hmap]
    exact (Matrix.PosDef.one.smul (hε_pos m)).add_posSemidef (hpsd t)
  have hex_seq : ∀ m : ℕ, ∃ V : Matrix (Fin (2 * n)) (Fin n) ℝ[X],
      M_seq m = Vᵀ * V ∧
        ∀ (k : Fin (2 * n)) (j : Fin n),
          2 * (V k j).natDegree ≤ ((M_seq m) j j).natDegree :=
    fun m ↦ exists_transpose_mul_self_of_posDef_eval (hM_seq_symm m) (hM_seq_pd m)
  choose V_seq hV_eq hV_deg using hex_seq
  have hM_seq_diag_deg : ∀ m (j : Fin n), ((M_seq m) j j).natDegree = (M j j).natDegree := by
    intro m j
    simp only [M_seq, Matrix.add_apply, Matrix.diagonal_apply_eq]
    by_cases h0 : (M j j).natDegree = 0
    · rw [h0]
      exact le_antisymm ((natDegree_add_le _ _).trans (by simp [h0])) (Nat.zero_le _)
    · exact natDegree_add_eq_left_of_natDegree_lt (by simp; omega)
  let D : ℕ := Finset.univ.sup fun j : Fin n ↦ (M j j).natDegree / 2
  have hV_deg_j : ∀ m k j, 2 * (V_seq m k j).natDegree ≤ (M j j).natDegree := by
    intro m k j
    rw [← hM_seq_diag_deg m j]
    exact hV_deg m k j
  have hV_deg_D : ∀ m k j, (V_seq m k j).natDegree ≤ D := by
    intro m k j
    have h1 : (V_seq m k j).natDegree ≤ (M j j).natDegree / 2 := by
      have := hV_deg_j m k j
      omega
    exact h1.trans (Finset.le_sup (f := fun i ↦ (M i i).natDegree / 2) (Finset.mem_univ j))
  obtain ⟨K, hK_nn, hK_bound⟩ := exists_coeff_bound_of_eval_nodes D
  let E_bound : ℝ :=
    ∑ j : Fin n, ∑ a : Fin (D + 1), Real.sqrt (|(M j j).eval (a : ℝ)| + 1)
  let R_rad : ℝ := (K + 1) * (E_bound + 1)
  have hcoeff_le : ∀ m (k : Fin (2 * n)) (j : Fin n) (r : Fin (D + 1)),
      |(V_seq m k j).coeff r| ≤ R_rad := by
    intro m k j r
    have hev_le : ∀ a : Fin (D + 1),
        |(V_seq m k j).eval (a : ℝ)| ≤ Real.sqrt (|(M j j).eval (a : ℝ)| + 1) := by
      intro a
      have hjj := congrArg (eval (a : ℝ)) (congrFun (congrFun (hV_eq m) j) j)
      simp only [M_seq, Matrix.add_apply, Matrix.diagonal_apply_eq, eval_add, eval_C,
        Matrix.mul_apply, Matrix.transpose_apply] at hjj
      have hsum_ev : (∑ l : Fin (2 * n), V_seq m l j * V_seq m l j).eval (a : ℝ) =
          ∑ l : Fin (2 * n), ((V_seq m l j).eval (a : ℝ)) ^ 2 := by
        change (evalRingHom (a : ℝ)) _ = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by change eval (a : ℝ) _ = _; rw [eval_mul, sq]
      rw [hsum_ev] at hjj
      have hsq_le : ((V_seq m k j).eval (a : ℝ)) ^ 2 ≤ |(M j j).eval (a : ℝ)| + 1 := by
        have hsingle : ((V_seq m k j).eval (a : ℝ)) ^ 2 ≤
            ∑ l : Fin (2 * n), ((V_seq m l j).eval (a : ℝ)) ^ 2 :=
          Finset.single_le_sum (f := fun l : Fin (2 * n) ↦ ((V_seq m l j).eval (a : ℝ)) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
        have h1 : (M j j).eval (a : ℝ) ≤ |(M j j).eval (a : ℝ)| := le_abs_self _
        have h2 := hε_le_one m
        linarith
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    have hsum_ev_le : ∑ a : Fin (D + 1), |(V_seq m k j).eval (a : ℝ)| ≤ E_bound := by
      calc ∑ a : Fin (D + 1), |(V_seq m k j).eval (a : ℝ)|
          ≤ ∑ a : Fin (D + 1), Real.sqrt (|(M j j).eval (a : ℝ)| + 1) :=
            Finset.sum_le_sum fun a _ ↦ hev_le a
        _ ≤ E_bound :=
            Finset.single_le_sum
              (f := fun i : Fin n ↦ ∑ a : Fin (D + 1), Real.sqrt (|(M i i).eval (a : ℝ)| + 1))
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
              (Finset.mem_univ j)
    have hE_nn : 0 ≤ E_bound :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    calc |(V_seq m k j).coeff r|
        ≤ K * ∑ a : Fin (D + 1), |(V_seq m k j).eval (a : ℝ)| :=
          hK_bound (V_seq m k j) (hV_deg_D m k j) r (Finset.mem_range.mpr r.2)
      _ ≤ K * E_bound := mul_le_mul_of_nonneg_left hsum_ev_le hK_nn
      _ ≤ R_rad := by dsimp [R_rad]; nlinarith
  let Space := (Fin (2 * n) × Fin n × Fin (D + 1)) → ℝ
  let coeffVec : ℕ → Space := fun m p ↦ (V_seq m p.1 p.2.1).coeff p.2.2
  have hmem_ball : ∀ m : ℕ, coeffVec m ∈ Metric.closedBall (0 : Space) R_rad := by
    intro m
    rw [Metric.mem_closedBall, dist_zero_right]
    have hR_nn : 0 ≤ R_rad := by
      have hE_nn : 0 ≤ E_bound :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      dsimp [R_rad]; positivity
    exact (pi_norm_le_iff_of_nonneg hR_nn).mpr fun p ↦ by
      simpa only [Real.norm_eq_abs] using hcoeff_le m p.1 p.2.1 p.2.2
  obtain ⟨c_lim, -, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : Space) R_rad).tendsto_subseq hmem_ball
  let V : Matrix (Fin (2 * n)) (Fin n) ℝ[X] :=
    Matrix.of fun k j ↦ ∑ r : Fin (D + 1), monomial r (c_lim (k, j, r))
  have hV_coeff : ∀ k j (s : ℕ),
      (V k j).coeff s = if hs : s < D + 1 then c_lim (k, j, ⟨s, hs⟩) else 0 := by
    intro k j s
    simp only [V, Matrix.of_apply, coeff_real_sum_finset, coeff_monomial]
    split_ifs with hs
    · rw [Finset.sum_eq_single ⟨s, hs⟩]
      · simp
      · intro r _ hr
        have hne : (r : ℕ) ≠ s := fun heq ↦ hr (Fin.ext heq)
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : (r : ℕ) ≠ s := by omega
      simp [hne]
  have hcoeff_tend : ∀ k j (s : ℕ),
      Tendsto (fun m ↦ (V_seq (φ m) k j).coeff s) atTop (𝓝 ((V k j).coeff s)) := by
    intro k j s
    rw [hV_coeff k j s]
    split_ifs with hs
    · exact (continuous_apply (k, j, ⟨s, hs⟩)).tendsto c_lim |>.comp hφ_tend
    · have hzero : ∀ m, (V_seq (φ m) k j).coeff s = 0 := by
        intro m
        have hlt : (V_seq (φ m) k j).natDegree < s := by
          have := hV_deg_D (φ m) k j
          omega
        exact coeff_eq_zero_of_natDegree_lt hlt
      simp_rw [hzero]
      exact tendsto_const_nhds
  refine ⟨V, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    ext s
    have hlhs_tend : Tendsto (fun m ↦ (M_seq (φ m) i j).coeff s) atTop (𝓝 ((M i j).coeff s)) := by
      simp only [M_seq, Matrix.add_apply, coeff_add]
      by_cases hij : i = j
      · subst i
        simp only [Matrix.diagonal_apply_eq, coeff_C]
        by_cases hs0 : s = 0
        · subst s
          simp only [↓reduceIte]
          have hsub_ε : Tendsto (fun m ↦ ε (φ m)) atTop (𝓝 0) :=
            hε_tendsto.comp hφ_mono.tendsto_atTop
          simpa only [add_zero] using (tendsto_const_nhds (x := (M j j).coeff 0)).add hsub_ε
        · simp only [hs0, ↓reduceIte, add_zero]
          exact tendsto_const_nhds
      · simp only [Matrix.diagonal_apply_ne _ hij, coeff_zero, add_zero]
        exact tendsto_const_nhds
    have hrhs_tend : Tendsto (fun m ↦ (((V_seq (φ m))ᵀ * V_seq (φ m)) i j).coeff s)
        atTop (𝓝 (((Vᵀ * V) i j).coeff s)) := by
      have hexp_mat : ∀ (U : Matrix (Fin (2 * n)) (Fin n) ℝ[X]),
          ((Uᵀ * U) i j).coeff s =
            ∑ k : Fin (2 * n), ∑ x ∈ Finset.antidiagonal s,
              (U k i).coeff x.1 * (U k j).coeff x.2 := by
        intro U
        simp only [Matrix.mul_apply, Matrix.transpose_apply, coeff_real_sum_finset, coeff_mul]
      simp_rw [hexp_mat]
      refine tendsto_sum_finset fun k _ ↦ tendsto_sum_finset fun x _ ↦ ?_
      exact (hcoeff_tend k i x.1).mul (hcoeff_tend k j x.2)
    have heq_seq : (fun m ↦ (M_seq (φ m) i j).coeff s) =
        fun m ↦ (((V_seq (φ m))ᵀ * V_seq (φ m)) i j).coeff s := by
      ext m
      rw [hV_eq (φ m)]
    rw [heq_seq] at hlhs_tend
    exact tendsto_nhds_unique hlhs_tend hrhs_tend
  · intro k j
    by_cases hV0 : V k j = 0
    · simp [hV0]
    · have hcoeff_nz : (V k j).coeff (V k j).natDegree ≠ 0 := by
        rw [coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hV0
      by_contra! hgt
      have hzero_seq : ∀ m, (V_seq (φ m) k j).coeff (V k j).natDegree = 0 := by
        intro m
        have hdeg_m := hV_deg_j (φ m) k j
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      have ht := hcoeff_tend k j (V k j).natDegree
      simp_rw [hzero_seq] at ht
      exact hcoeff_nz (tendsto_nhds_unique ht tendsto_const_nhds)

/-- Existential rank-unconstrained corollary of
`Optimization.SumOfSquares.exists_transpose_mul_self_of_posSemidef_eval`. -/
theorem exists_fin_transpose_mul_self_of_posSemidef_eval {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ[X]} (hsymm : M.IsSymm)
    (hpsd : ∀ t : ℝ, (M.map (eval t)).PosSemidef) :
    ∃ (s : ℕ) (V : Matrix (Fin s) (Fin n) ℝ[X]),
      M = Vᵀ * V ∧ ∀ (k : Fin s) (j : Fin n), 2 * (V k j).natDegree ≤ (M j j).natDegree := by
  obtain ⟨V, hMV, hdeg⟩ := exists_transpose_mul_self_of_posSemidef_eval hsymm hpsd
  exact ⟨2 * n, V, hMV, hdeg⟩

end DjokovicRealMatrixSOS

/-! ### Choi–Lam–Reznick bidegree `(m, 2)` multivariate sum-of-squares theorem -/

section ChoiLamReznickBidegree

/-- Embed a univariate polynomial `p : ℝ[X]` into `MvPolynomial (Option (Fin r)) ℝ` along the
distinguished variable `none`. -/
private noncomputable def liftPolyNone {r : ℕ} : ℝ[X] →+* MvPolynomial (Option (Fin r)) ℝ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X none)

private lemma eval_liftPolyNone {r : ℕ} (p : ℝ[X]) (y₁ : ℝ) (y₂ : Fin r → ℝ) :
    MvPolynomial.eval (Option.elim' y₁ y₂) (liftPolyNone p) = p.eval y₁ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, eval_add]
  | monomial k c =>
    simp [liftPolyNone]

private lemma liftPolyNone_monomial {r : ℕ} (k : ℕ) (c : ℝ) :
    liftPolyNone (r := r) (monomial k c) = MvPolynomial.monomial (Finsupp.single none k) c := by
  simp only [liftPolyNone, coe_eval₂RingHom, eval₂_monomial]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]

private lemma support_liftPolyNone {r : ℕ} (p : ℝ[X]) {α : Option (Fin r) →₀ ℕ}
    (hα : α ∈ (liftPolyNone p).support) :
    α none ≤ p.natDegree ∧ ∀ j : Fin r, α (some j) = 0 := by
  have heq : liftPolyNone (r := r) p =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        MvPolynomial.monomial (Finsupp.single none k) (p.coeff k) := by
    have hp_sum := p.as_sum_range' (p.natDegree + 1) (Nat.lt_succ_self _)
    conv_lhs => rw [hp_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact liftPolyNone_monomial k (p.coeff k)
  rw [heq] at hα
  have hmem := MvPolynomial.support_sum hα
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨k, hk_range, hk_supp⟩ := hmem
  have hsingle := MvPolynomial.support_monomial_subset hk_supp
  rw [Finset.mem_singleton] at hsingle
  subst hsingle
  rw [Finset.mem_range_succ_iff] at hk_range
  refine ⟨by simpa using hk_range, fun j ↦ ?_⟩
  simp

private lemma y2_basis_of_sum_le_two {r : ℕ} {β : Fin r →₀ ℕ}
    (hβ : ∑ j : Fin r, β j ≤ 2) :
    β = 0 ∨ (∃ i : Fin r, β = Finsupp.single i 1) ∨
      (∃ i j : Fin r, i ≤ j ∧ β = Finsupp.single i 1 + Finsupp.single j 1) := by
  interval_cases hsum : ∑ j : Fin r, β j
  · left
    ext j
    exact Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := fun j : Fin r ↦ β j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum.le)
  · right; left
    have hex : ∃ i : Fin r, β i ≠ 0 := by
      by_contra! hall
      simp [hall] at hsum
    obtain ⟨i, hi_nz⟩ := hex
    have hi_le : β i ≤ 1 :=
      (Finset.single_le_sum (f := fun j : Fin r ↦ β j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le
    have hi1 : β i = 1 := by omega
    refine ⟨i, Finsupp.ext fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst k; simp [hi1]
    · have hs : (Finsupp.single i 1 : Fin r →₀ ℕ) k = 0 := Finsupp.single_eq_of_ne hki
      rw [hs]
      by_contra hknz
      have hpair : β i + β k ≤ ∑ j : Fin r, β j := by
        rw [← Finset.sum_pair (Ne.symm hki)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
  · right; right
    by_cases hex2 : ∃ i : Fin r, 2 ≤ β i
    · obtain ⟨i, hi2⟩ := hex2
      have hi_le : β i ≤ 2 :=
        (Finset.single_le_sum (f := fun j : Fin r ↦ β j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le
      have hi_eq : β i = 2 := by omega
      refine ⟨i, i, le_rfl, Finsupp.ext fun k ↦ ?_⟩
      by_cases hki : k = i
      · subst k; simp [hi_eq]
      · have hs : (Finsupp.single i 1 : Fin r →₀ ℕ) k = 0 := Finsupp.single_eq_of_ne hki
        simp only [Finsupp.coe_add, Pi.add_apply, hs, add_zero]
        by_contra hknz
        have hpair : β i + β k ≤ ∑ j : Fin r, β j := by
          rw [← Finset.sum_pair (Ne.symm hki)]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
    · push Not at hex2
      have hex1 : ∃ i : Fin r, β i ≠ 0 := by
        by_contra! hall
        simp [hall] at hsum
      obtain ⟨i₁, hi₁_nz⟩ := hex1
      have hi₁_lt := hex2 i₁
      have hi₁_eq : β i₁ = 1 := by omega
      have hex_other : ∃ i₂ : Fin r, i₂ ≠ i₁ ∧ β i₂ ≠ 0 := by
        by_contra! hall
        have hsum1 : ∑ j : Fin r, β j = β i₁ := by
          rw [Finset.sum_eq_single i₁]
          · intro j _ hji; exact hall j hji
          · intro h; exact False.elim (h (Finset.mem_univ i₁))
        omega
      obtain ⟨i₂, hi₂_ne, hi₂_nz⟩ := hex_other
      have hi₂_lt := hex2 i₂
      have hi₂_eq : β i₂ = 1 := by omega
      have hβ_eq : β = Finsupp.single i₁ 1 + Finsupp.single i₂ 1 := by
        ext k
        by_cases hk1 : k = i₁
        · subst k; simp [hi₁_eq, Finsupp.single_eq_of_ne hi₂_ne.symm]
        · by_cases hk2 : k = i₂
          · subst k; simp [hi₂_eq, Finsupp.single_eq_of_ne hi₂_ne]
          · have hs1 : (Finsupp.single i₁ 1 : Fin r →₀ ℕ) k = 0 := Finsupp.single_eq_of_ne hk1
            have hs2 : (Finsupp.single i₂ 1 : Fin r →₀ ℕ) k = 0 := Finsupp.single_eq_of_ne hk2
            simp only [Finsupp.coe_add, Pi.add_apply, hs1, hs2, add_zero]
            by_contra hknz
            have htriple : β i₁ + (β i₂ + β k) ≤ ∑ j : Fin r, β j := by
              have hdisj1 : i₁ ∉ ({i₂, k} : Finset (Fin r)) := by
                simp [hi₂_ne.symm, Ne.symm hk1]
              have hdisj2 : i₂ ≠ k := Ne.symm hk2
              have hsub : ({i₁, i₂, k} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
              have hle := Finset.sum_le_sum_of_subset hsub (f := fun j ↦ β j)
              rwa [Finset.sum_insert hdisj1, Finset.sum_pair hdisj2] at hle
            omega
      rcases le_total i₁ i₂ with hle | hge
      · exact ⟨i₁, i₂, hle, hβ_eq⟩
      · exact ⟨i₂, i₁, hge, by rw [hβ_eq, add_comm]⟩

/-- **Choi–Lam–Reznick (1980, Section 7) Bidegree `(m, 2)` Polynomial SOS Theorem**:
let `f : MvPolynomial (Option (Fin r)) ℝ` (where `none` represents the scalar variable `Y₁` and
`some j` represents `Y₂ⱼ` for `j : Fin r`) have degree at most `m` in `Y₁`, total degree at most
`2` in `Y₂`, and satisfy `0 ≤ f(y₁, y₂)` for all `y₁ : ℝ` and `y₂ : Fin r → ℝ`.
Then `f` is a sum of `2 * (r + 1)` squares of polynomials each having degree at most `m / 2` in
`Y₁`, total degree at most `1` in `Y₂`, and total degree at most `m / 2 + 1`. -/
theorem exists_sos_of_deg_y2_le_two {r m : ℕ}
    {f : MvPolynomial (Option (Fin r)) ℝ}
    (hdeg₁ : ∀ α ∈ f.support, α none ≤ m)
    (hdeg₂ : ∀ α ∈ f.support, ∑ j : Fin r, α (some j) ≤ 2)
    (hnonneg : ∀ (y₁ : ℝ) (y₂ : Fin r → ℝ),
      0 ≤ MvPolynomial.eval (Option.elim' y₁ y₂) f) :
    ∃ h : Fin (2 * (r + 1)) → MvPolynomial (Option (Fin r)) ℝ,
      f = ∑ k, h k ^ 2 ∧
      (∀ k, ∀ α ∈ (h k).support, 2 * α none ≤ m) ∧
      (∀ k, ∀ α ∈ (h k).support, ∑ j : Fin r, α (some j) ≤ 1) ∧
      (∀ k, (h k).totalDegree ≤ m / 2 + 1) := by
  classical
  let mkIdx0 : ℕ → (Option (Fin r) →₀ ℕ) := fun k ↦ Finsupp.single none k
  let mkIdx1 : Fin r → ℕ → (Option (Fin r) →₀ ℕ) :=
    fun i k ↦ Finsupp.single none k + Finsupp.single (some i) 1
  let mkIdx2 : Fin r → Fin r → ℕ → (Option (Fin r) →₀ ℕ) :=
    fun i j k ↦ Finsupp.single none k + Finsupp.single (some i) 1 + Finsupp.single (some j) 1
  let c₀ : ℝ[X] := ∑ k ∈ Finset.range (m + 1), monomial k (f.coeff (mkIdx0 k))
  let b : Fin r → ℝ[X] := fun i ↦
    ∑ k ∈ Finset.range (m + 1), monomial k (f.coeff (mkIdx1 i k))
  let a : Fin r → Fin r → ℝ[X] := fun i j ↦
    ∑ k ∈ Finset.range (m + 1),
      monomial k ((if i = j then (1 : ℝ) else 1 / 2) * f.coeff (mkIdx2 i j k))
  have hc₀_deg : c₀.natDegree ≤ m := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    exact (natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.mp hk)
  have ha_deg : ∀ i, (a i i).natDegree ≤ m := by
    intro i
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    exact (natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.mp hk)
  have ha_symm : ∀ i j, a i j = a j i := by
    intro i j
    have hidx : ∀ k, mkIdx2 i j k = mkIdx2 j i k := fun k ↦ by simp only [mkIdx2]; abel
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [a, hij, Ne.symm hij, ↓reduceIte, hidx]
  let zVec : Option (Fin r) → MvPolynomial (Option (Fin r)) ℝ :=
    Option.elim' 1 (fun i ↦ MvPolynomial.X (some i))
  let M_opt : Matrix (Option (Fin r)) (Option (Fin r)) ℝ[X] :=
    Matrix.of fun u v ↦
      match u, v with
      | none, none => c₀
      | none, some j => (1 / 2 : ℝ) • b j
      | some i, none => (1 / 2 : ℝ) • b i
      | some i, some j => a i j
  have hf_quad : f =
      ∑ u : Option (Fin r), ∑ v : Option (Fin r),
        liftPolyNone (M_opt u v) * zVec u * zVec v := by
    have hRHS : ∑ u : Option (Fin r), ∑ v : Option (Fin r),
          liftPolyNone (M_opt u v) * zVec u * zVec v =
        liftPolyNone c₀ +
          (∑ i : Fin r, liftPolyNone (b i) * MvPolynomial.X (some i)) +
          ∑ i : Fin r, ∑ j : Fin r,
            liftPolyNone (a i j) * MvPolynomial.X (some i) * MvPolynomial.X (some j) := by
      simp only [Fintype.sum_option, M_opt, Matrix.of_apply, zVec, Option.elim'_none,
        Option.elim'_some, mul_one]
      have hb_half : ∀ i : Fin r,
          liftPolyNone (r := r) ((1 / 2 : ℝ) • b i) =
            MvPolynomial.C (1 / 2 : ℝ) * liftPolyNone (b i) := by
        intro i
        rw [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul]
        simp [liftPolyNone]
      simp_rw [hb_half]
      have h1 : (∑ x : Fin r, MvPolynomial.C (1 / 2 : ℝ) * liftPolyNone (b x) *
            MvPolynomial.X (some x)) +
          ∑ x : Fin r,
            (MvPolynomial.C (1 / 2 : ℝ) * liftPolyNone (b x) * MvPolynomial.X (some x) +
              ∑ y : Fin r,
                liftPolyNone (a x y) * MvPolynomial.X (some x) * MvPolynomial.X (some y)) =
          (∑ i : Fin r, liftPolyNone (b i) * MvPolynomial.X (some i)) +
            ∑ i : Fin r, ∑ j : Fin r,
              liftPolyNone (a i j) * MvPolynomial.X (some i) * MvPolynomial.X (some j) := by
        rw [Finset.sum_add_distrib, ← add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have htwo : MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ) =
            (1 : MvPolynomial (Option (Fin r)) ℝ) := by
          rw [← map_add]; norm_num
        calc MvPolynomial.C (1 / 2 : ℝ) * liftPolyNone (b i) * MvPolynomial.X (some i) +
              MvPolynomial.C (1 / 2 : ℝ) * liftPolyNone (b i) * MvPolynomial.X (some i)
            = (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ)) *
                liftPolyNone (b i) * MvPolynomial.X (some i) := by ring
          _ = liftPolyNone (b i) * MvPolynomial.X (some i) := by rw [htwo, one_mul]
      rw [add_assoc, h1, ← add_assoc]
    rw [hRHS]
    have hexp_c₀ : liftPolyNone (r := r) c₀ =
        ∑ k ∈ Finset.range (m + 1), MvPolynomial.monomial (mkIdx0 k) (f.coeff (mkIdx0 k)) := by
      simp only [c₀, map_sum, liftPolyNone_monomial, mkIdx0]
    have hexp_b : ∀ i : Fin r,
        liftPolyNone (b i) * MvPolynomial.X (some i) =
          ∑ k ∈ Finset.range (m + 1),
            MvPolynomial.monomial (mkIdx1 i k) (f.coeff (mkIdx1 i k)) := by
      intro i
      simp only [b, map_sum, Finset.sum_mul, liftPolyNone_monomial, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one, mkIdx1]
    have hexp_a : ∀ i j : Fin r,
        liftPolyNone (a i j) * MvPolynomial.X (some i) * MvPolynomial.X (some j) =
          ∑ k ∈ Finset.range (m + 1),
            MvPolynomial.monomial (mkIdx2 i j k)
              ((if i = j then (1 : ℝ) else 1 / 2) * f.coeff (mkIdx2 i j k)) := by
      intro i j
      simp only [a, map_sum, Finset.sum_mul, liftPolyNone_monomial, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one, mkIdx2]
    rw [hexp_c₀]
    simp_rw [hexp_b, hexp_a]
    ext α
    have hcoeff_add : ∀ p q : MvPolynomial (Option (Fin r)) ℝ,
        (p + q).coeff α = p.coeff α + q.coeff α := fun p q ↦ by simp
    rw [hcoeff_add, hcoeff_add]
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hα_supp : α ∈ f.support
    · have hk_le : α none ≤ m := hdeg₁ α hα_supp
      have hk_mem : α none ∈ Finset.range (m + 1) := Finset.mem_range_succ_iff.mpr hk_le
      let β : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j ↦ α (some j))
      have hβ_apply : ∀ j : Fin r, β j = α (some j) := fun _ ↦ rfl
      have hβ_sum : ∑ j : Fin r, β j ≤ 2 := hdeg₂ α hα_supp
      rcases y2_basis_of_sum_le_two hβ_sum with hβ0 | ⟨i₀, hβ1⟩ | ⟨i₀, j₀, hij_le, hβ2⟩
      · -- Case deg_{Y₂}(α) = 0
        have hα0 : α = mkIdx0 (α none) := by
          ext u; cases u with
          | none => simp [mkIdx0]
          | some j =>
            have hj0 : α (some j) = 0 := by rw [← hβ_apply, hβ0]; rfl
            simp [mkIdx0, hj0]
        have hsum1 : (∑ k ∈ Finset.range (m + 1),
              if mkIdx0 k = α then f.coeff (mkIdx0 k) else 0) = f.coeff α := by
          rw [Finset.sum_eq_single (α none)]
          · rw [← hα0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · intro k _ hkne
            rw [ite_eq_right_iff.mpr]; intro heq
            exact False.elim
              (hkne (by have := congrArg (fun x ↦ x none) heq; simpa [mkIdx0] using this))
          · intro h; exact False.elim (h hk_mem)
        have hsum2 : (∑ i : Fin r, ∑ k ∈ Finset.range (m + 1),
              if mkIdx1 i k = α then f.coeff (mkIdx1 i k) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
          rw [ite_eq_right_iff.mpr]; intro heq
          have := congrArg (fun x ↦ x (some i)) (heq.trans hα0)
          simp [mkIdx1, mkIdx0] at this
        have hsum3 : (∑ i : Fin r, ∑ j : Fin r, ∑ k ∈ Finset.range (m + 1),
              if mkIdx2 i j k = α then
                (if i = j then (1 : ℝ) else 1 / 2) * f.coeff (mkIdx2 i j k)
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
            Finset.sum_eq_zero fun k _ ↦ ?_
          rw [ite_eq_right_iff.mpr]; intro heq
          have := congrArg (fun x ↦ x (some i)) (heq.trans hα0)
          by_cases hij : i = j
          · subst hij; simp [mkIdx2, mkIdx0] at this
          · have hne_opt : (some j : Option (Fin r)) ≠ some i :=
              (Option.some_injective _).ne (Ne.symm hij)
            have hsj : (Finsupp.single (some j) 1 : Option (Fin r) →₀ ℕ) (some i) = 0 :=
              Finsupp.single_eq_of_ne hne_opt.symm
            simp [mkIdx2, mkIdx0, hsj] at this
        rw [hsum1, hsum2, hsum3, add_zero, add_zero]
      · -- Case deg_{Y₂}(α) = 1
        have hα1 : α = mkIdx1 i₀ (α none) := by
          ext u; cases u with
          | none => simp [mkIdx1]
          | some j =>
            have hj1 : α (some j) = (Finsupp.single i₀ 1 : Fin r →₀ ℕ) j := by
              rw [← hβ_apply, hβ1]
            by_cases hji₀ : j = i₀
            · subst j; simp [mkIdx1, hj1]
            · have hne_opt : (some j : Option (Fin r)) ≠ some i₀ :=
                (Option.some_injective _).ne hji₀
              have hs1 : (Finsupp.single i₀ 1 : Fin r →₀ ℕ) j = 0 :=
                Finsupp.single_eq_of_ne hji₀
              have hs2 : (Finsupp.single (some i₀) 1 : Option (Fin r) →₀ ℕ) (some j) = 0 :=
                Finsupp.single_eq_of_ne hne_opt
              have hnz : (Finsupp.single none (α none) : Option (Fin r) →₀ ℕ) (some j) = 0 := by
                simp
              rw [hj1, hs1]
              simp only [mkIdx1, Finsupp.coe_add, Pi.add_apply, hnz, hs2, add_zero]
        have hsum1 : (∑ k ∈ Finset.range (m + 1),
              if mkIdx0 k = α then f.coeff (mkIdx0 k) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [ite_eq_right_iff.mpr]; intro heq
          have := congrArg (fun x ↦ x (some i₀)) (heq.trans hα1)
          simp [mkIdx0, mkIdx1] at this
        have hsum2 : (∑ i : Fin r, ∑ k ∈ Finset.range (m + 1),
              if mkIdx1 i k = α then f.coeff (mkIdx1 i k) else 0) = f.coeff α := by
          rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single (α none)]
            · rw [← hα1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            · intro k _ hkne
              rw [ite_eq_right_iff.mpr]; intro heq
              exact False.elim
                (hkne (by have := congrArg (fun x ↦ x none) heq; simpa [mkIdx1] using this))
            · intro h; exact False.elim (h hk_mem)
          · intro i _ hii₀
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [ite_eq_right_iff.mpr]; intro heq
            have := congrArg (fun x ↦ x (some i)) (heq.trans hα1)
            simp [mkIdx1, Ne.symm hii₀] at this
          · intro h; exact False.elim (h (Finset.mem_univ i₀))
        have hsum3 : (∑ i : Fin r, ∑ j : Fin r, ∑ k ∈ Finset.range (m + 1),
              if mkIdx2 i j k = α then
                (if i = j then (1 : ℝ) else 1 / 2) * f.coeff (mkIdx2 i j k)
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
            Finset.sum_eq_zero fun k _ ↦ ?_
          rw [ite_eq_right_iff.mpr]; intro heq
          have hsum_eq : ∑ l : Fin r, (mkIdx2 i j k) (some l) = ∑ l : Fin r, α (some l) := by
            rw [heq]
          have hlhs2 : ∑ l : Fin r, (mkIdx2 i j k) (some l) = 2 := by
            simp only [mkIdx2, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
            have h0 : ∑ l : Fin r, (Finsupp.single none k : Option (Fin r) →₀ ℕ) (some l) = 0 := by
              simp
            have h1s : ∀ u : Fin r,
                ∑ l : Fin r, (Finsupp.single (some u) 1 : Option (Fin r) →₀ ℕ) (some l) = 1 := by
              intro u
              rw [Finset.sum_eq_single u]
              · simp
              · intro l _ hlu; simp [(Option.some_injective _).ne (Ne.symm hlu)]
              · intro h; exact False.elim (h (Finset.mem_univ u))
            rw [h0, h1s i, h1s j]
          have hrhs1 : ∑ l : Fin r, α (some l) = 1 := by
            simp_rw [← hβ_apply, hβ1]
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro l _ hli₀; simp [Ne.symm hli₀]
            · intro h; exact False.elim (h (Finset.mem_univ i₀))
          omega
        rw [hsum1, hsum2, hsum3, zero_add, add_zero]
      · -- Case deg_{Y₂}(α) = 2
        have hα_sum2 : ∑ l : Fin r, α (some l) = 2 := by
          simp_rw [← hβ_apply, hβ2, Finsupp.coe_add, Pi.add_apply]
          rw [Finset.sum_add_distrib]
          have hs_one : ∀ u : Fin r, ∑ l : Fin r, (Finsupp.single u 1 : Fin r →₀ ℕ) l = 1 := by
            intro u
            rw [Finset.sum_eq_single u]
            · simp
            · intro l _ hlu; simp [Ne.symm hlu]
            · intro h; exact False.elim (h (Finset.mem_univ u))
          rw [hs_one i₀, hs_one j₀]
        have hα2 : α = mkIdx2 i₀ j₀ (α none) := by
          ext u; cases u with
          | none => simp [mkIdx2]
          | some l =>
            have hl2 : α (some l) =
                (Finsupp.single i₀ 1 + Finsupp.single j₀ 1 : Fin r →₀ ℕ) l := by
              rw [← hβ_apply, hβ2]
            have hnone0 : (Finsupp.single none (α none) : Option (Fin r) →₀ ℕ) (some l) = 0 := by
              simp
            simp only [mkIdx2, hl2, Finsupp.coe_add, Pi.add_apply, hnone0, zero_add]
            congr 1
            · by_cases hli : l = i₀
              · subst l; simp
              · have hs1 : (Finsupp.single i₀ 1 : Fin r →₀ ℕ) l = 0 := Finsupp.single_eq_of_ne hli
                have hs2 : (Finsupp.single (some i₀) 1 : Option (Fin r) →₀ ℕ) (some l) = 0 :=
                  Finsupp.single_eq_of_ne ((Option.some_injective _).ne hli)
                rw [hs1, hs2]
            · by_cases hlj : l = j₀
              · subst l; simp
              · have hs1 : (Finsupp.single j₀ 1 : Fin r →₀ ℕ) l = 0 := Finsupp.single_eq_of_ne hlj
                have hs2 : (Finsupp.single (some j₀) 1 : Option (Fin r) →₀ ℕ) (some l) = 0 :=
                  Finsupp.single_eq_of_ne ((Option.some_injective _).ne hlj)
                rw [hs1, hs2]
        have hsum1 : (∑ k ∈ Finset.range (m + 1),
              if mkIdx0 k = α then f.coeff (mkIdx0 k) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [ite_eq_right_iff.mpr]; intro heq
          have hsum_eq : ∑ l : Fin r, (mkIdx0 k) (some l) = ∑ l : Fin r, α (some l) := by rw [heq]
          have hlhs0 : ∑ l : Fin r, (mkIdx0 k) (some l) = 0 := by simp [mkIdx0]
          omega
        have hsum2 : (∑ i : Fin r, ∑ k ∈ Finset.range (m + 1),
              if mkIdx1 i k = α then f.coeff (mkIdx1 i k) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
          rw [ite_eq_right_iff.mpr]; intro heq
          have hsum_eq : ∑ l : Fin r, (mkIdx1 i k) (some l) = ∑ l : Fin r, α (some l) := by
            rw [heq]
          have hlhs1 : ∑ l : Fin r, (mkIdx1 i k) (some l) = 1 := by
            simp only [mkIdx1, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
            rw [show (∑ l : Fin r, (Finsupp.single none k : Option (Fin r) →₀ ℕ) (some l)) = 0 by
              simp]
            rw [zero_add, Finset.sum_eq_single i]
            · simp
            · intro l _ hli; simp [(Option.some_injective _).ne (Ne.symm hli)]
            · intro h; exact False.elim (h (Finset.mem_univ i))
          omega
        have hmk2_eq_iff : ∀ (i j : Fin r) (k : ℕ),
            mkIdx2 i j k = α ↔ k = α none ∧ ((i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) := by
          intro i j k
          refine ⟨fun heq ↦ ?_, fun ⟨hk_eq, hij_cases⟩ ↦ ?_⟩
          · have hk_eq : k = α none := by
              have := congrArg (fun x ↦ x none) heq
              simpa [mkIdx2] using this
            refine ⟨hk_eq, ?_⟩
            have h_some : ∀ l : Fin r,
                (if i = l then 1 else 0) + (if j = l then 1 else 0) =
                  (if i₀ = l then 1 else 0) + (if j₀ = l then 1 else 0) := by
              intro l
              have hl := congrArg (fun x ↦ x (some l)) (heq.trans hα2)
              have hs_val : ∀ u : Fin r,
                  (Finsupp.single (some u) 1 : Option (Fin r) →₀ ℕ) (some l) =
                    if u = l then 1 else 0 := by
                intro u
                by_cases hul : u = l
                · subst hul; simp
                · simp [hul, (Option.some_injective _).ne hul]
              have hnone_z : ∀ c : ℕ,
                  (Finsupp.single none c : Option (Fin r) →₀ ℕ) (some l) = 0 := fun _ ↦ by simp
              simpa only [mkIdx2, Finsupp.coe_add, Pi.add_apply, hnone_z, zero_add, hs_val] using hl
            have hi_mem : i = i₀ ∨ i = j₀ := by
              have h_at_i := h_some i
              simp only [↓reduceIte] at h_at_i
              by_contra! hne
              simp [hne.1.symm, hne.2.symm] at h_at_i
            rcases hi_mem with hi_eq | hi_eq
            · left
              refine ⟨hi_eq, ?_⟩
              by_cases hj : j = j₀
              · exact hj
              · have h_at_j₀ := h_some j₀
                rw [hi_eq] at h_at_j₀
                by_cases hij₀ : i₀ = j₀
                · subst j₀; simp [hj] at h_at_j₀
                · simp [hij₀, hj] at h_at_j₀
            · right
              refine ⟨hi_eq, ?_⟩
              by_cases hj : j = i₀
              · exact hj
              · have h_at_i₀ := h_some i₀
                rw [hi_eq] at h_at_i₀
                by_cases hij₀ : j₀ = i₀
                · subst j₀; simp [hj] at h_at_i₀
                · simp [hij₀, hj] at h_at_i₀
          · subst k
            rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hα2.symm
            · have hcomm : mkIdx2 i j (α none) = mkIdx2 j i (α none) := by
                simp only [mkIdx2]; abel
              exact hcomm.trans hα2.symm
        have hsum3 : (∑ i : Fin r, ∑ j : Fin r, ∑ k ∈ Finset.range (m + 1),
              if mkIdx2 i j k = α then
                (if i = j then (1 : ℝ) else 1 / 2) * f.coeff (mkIdx2 i j k)
              else 0) = f.coeff α := by
          have dinner : ∀ i j : Fin r,
              (∑ k ∈ Finset.range (m + 1),
                if mkIdx2 i j k = α then
                  (if i = j then (1 : ℝ) else 1 / 2) * f.coeff (mkIdx2 i j k)
                else 0) =
              if (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀) then
                (if i = j then (1 : ℝ) else 1 / 2) * f.coeff α
              else 0 := by
            intro i j
            simp_rw [hmk2_eq_iff i j]
            by_cases hij_c : (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)
            · simp only [hij_c, and_true, ↓reduceIte]
              rw [Finset.sum_eq_single (α none)]
              · simp only [↓reduceIte]
                have heq_α : mkIdx2 i j (α none) = α := (hmk2_eq_iff i j (α none)).mpr ⟨rfl, hij_c⟩
                rw [heq_α]
              · intro k _ hkne; simp [hkne]
              · intro h; exact False.elim (h hk_mem)
            · simp [hij_c]
          simp_rw [dinner]
          by_cases hij_eq : i₀ = j₀
          · subst j₀
            rw [Finset.sum_eq_single i₀]
            · rw [Finset.sum_eq_single i₀]
              · simp
              · intro j _ hji₀; simp [hji₀]
              · intro h; exact False.elim (h (Finset.mem_univ i₀))
            · intro i _ hii₀
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              simp [hii₀]
            · intro h; exact False.elim (h (Finset.mem_univ i₀))
          · have hsub_pair : (∑ i : Fin r, ∑ j : Fin r,
                if (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀) then
                  (if i = j then (1 : ℝ) else 1 / 2) * f.coeff α
                else 0) =
                ∑ i ∈ ({i₀, j₀} : Finset (Fin r)), ∑ j : Fin r,
                  if (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀) then
                    (if i = j then (1 : ℝ) else 1 / 2) * f.coeff α
                  else 0 := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.1, hi.2]
            rw [hsub_pair, Finset.sum_pair hij_eq]
            have hs1 : (∑ j : Fin r,
                if (i₀ = i₀ ∧ j = j₀) ∨ (i₀ = j₀ ∧ j = i₀) then
                  (if i₀ = j then (1 : ℝ) else 1 / 2) * f.coeff α
                else 0) = (1 / 2 : ℝ) * f.coeff α := by
              rw [Finset.sum_eq_single j₀]
              · simp [hij_eq]
              · intro j _ hjj₀; simp [hij_eq, hjj₀]
              · intro h; exact False.elim (h (Finset.mem_univ j₀))
            have hs2 : (∑ j : Fin r,
                if (j₀ = i₀ ∧ j = j₀) ∨ (j₀ = j₀ ∧ j = i₀) then
                  (if j₀ = j then (1 : ℝ) else 1 / 2) * f.coeff α
                else 0) = (1 / 2 : ℝ) * f.coeff α := by
              rw [Finset.sum_eq_single i₀]
              · simp [Ne.symm hij_eq]
              · intro j _ hji₀; simp [Ne.symm hij_eq, hji₀]
              · intro h; exact False.elim (h (Finset.mem_univ i₀))
            rw [hs1, hs2]
            ring
        rw [hsum1, hsum2, hsum3, zero_add, zero_add]
    · -- α ∉ f.support: both sides are 0!
      have hf0 : f.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα_supp
      rw [hf0]
      have h0_1 : (∑ k ∈ Finset.range (m + 1),
            if mkIdx0 k = α then f.coeff (mkIdx0 k) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by split_ifs with h <;> simp [h, hf0]
      have h0_2 : (∑ i : Fin r, ∑ k ∈ Finset.range (m + 1),
            if mkIdx1 i k = α then f.coeff (mkIdx1 i k) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
          split_ifs with h <;> simp [h, hf0]
      have h0_3 : (∑ i : Fin r, ∑ j : Fin r, ∑ k ∈ Finset.range (m + 1),
            if mkIdx2 i j k = α then
              (if i = j then (1 : ℝ) else 1 / 2) * f.coeff (mkIdx2 i j k)
            else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          Finset.sum_eq_zero fun k _ ↦ by split_ifs with h <;> simp [h, hf0]
      rw [h0_1, h0_2, h0_3, add_zero, add_zero]
  -- Reindex `M_opt` by `Fin (r + 1)` via `finSuccEquiv r`!
  let eOpt : Fin (r + 1) ≃ Option (Fin r) := finSuccEquiv r
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ[X] :=
    Matrix.of fun p q ↦ M_opt (eOpt p) (eOpt q)
  have hM_symm : M.IsSymm := by
    refine Matrix.ext fun p q ↦ ?_
    simp only [M, Matrix.transpose_apply, Matrix.of_apply]
    cases hp : eOpt p <;> cases hq : eOpt q <;> simp [M_opt, ha_symm]
  have hM_diag_deg : ∀ j : Fin (r + 1), (M j j).natDegree ≤ m := by
    intro j
    simp only [M, Matrix.of_apply]
    cases hj : eOpt j with
    | none => exact hc₀_deg
    | some i => exact ha_deg i
  -- Prove `∀ t : ℝ, (M.map (eval t)).PosSemidef` by scaling `(x_none, x_some)` and continuity!
  have hM_psd : ∀ t : ℝ, (M.map (eval t)).PosSemidef := by
    intro t
    have hherm : (M.map (eval t)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      refine Matrix.ext fun p q ↦ ?_
      simp only [Matrix.transpose_apply, Matrix.map_apply]
      have hpq := congrFun (congrFun hM_symm p) q
      simp only [Matrix.transpose_apply] at hpq
      rw [hpq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
    rw [star_trivial]
    let xOpt : Option (Fin r) → ℝ := fun u ↦ x (eOpt.symm u)
    have hquad_eq_opt : x ⬝ᵥ (M.map (eval t)).mulVec x =
        xOpt ⬝ᵥ (M_opt.map (eval t)).mulVec xOpt := by
      simp only [dotProduct, Matrix.mulVec, M, Matrix.map_apply, Matrix.of_apply, xOpt]
      refine Fintype.sum_equiv eOpt _ _ fun p ↦ ?_
      rw [eOpt.symm_apply_apply]
      congr 1
      refine Fintype.sum_equiv eOpt _ _ fun q ↦ ?_
      rw [eOpt.symm_apply_apply]
    rw [hquad_eq_opt]
    have hquad_w : ∀ s : ℝ, s ≠ 0 →
        0 ≤ (Option.elim' s (fun i ↦ xOpt (some i))) ⬝ᵥ
          (M_opt.map (eval t)).mulVec (Option.elim' s (fun i ↦ xOpt (some i))) := by
      intro s hs
      let y₂ : Fin r → ℝ := fun i ↦ xOpt (some i) / s
      have hnn := hnonneg t y₂
      have heval_zVec : ∀ u : Option (Fin r),
          MvPolynomial.eval (Option.elim' t y₂) (zVec u) = Option.elim' 1 y₂ u := by
        intro u
        cases u <;> simp [zVec]
      have heval_f : MvPolynomial.eval (Option.elim' t y₂) f =
          ∑ u : Option (Fin r), ∑ v : Option (Fin r),
            ((M_opt u v).eval t) *
              (Option.elim' 1 y₂ u) * (Option.elim' 1 y₂ v) := by
        conv_lhs => rw [hf_quad]
        rw [map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [map_mul, eval_liftPolyNone, heval_zVec]
      have hscale : ∀ u : Option (Fin r),
          s * Option.elim' 1 y₂ u = Option.elim' s (fun i ↦ xOpt (some i)) u := by
        intro u
        cases u with
        | none => simp
        | some i =>
          simp only [Option.elim'_some, y₂]
          exact mul_div_cancel₀ _ hs
      have hprod_eq : (Option.elim' s (fun i ↦ xOpt (some i))) ⬝ᵥ
            (M_opt.map (eval t)).mulVec (Option.elim' s (fun i ↦ xOpt (some i))) =
          s ^ 2 * MvPolynomial.eval (Option.elim' t y₂) f := by
        rw [heval_f, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← hscale u, ← hscale v]
        ring
      rw [hprod_eq]
      exact mul_nonneg (sq_nonneg s) hnn
    by_cases hs0 : xOpt none = 0
    · -- Continuity as `s → 0` along `s_m = 1 / (m + 1)`!
      let wSeq : ℕ → Option (Fin r) → ℝ :=
        fun k ↦ Option.elim' (1 / ((k : ℝ) + 1)) (fun i ↦ xOpt (some i))
      have hw_tend : Filter.Tendsto wSeq Filter.atTop (nhds xOpt) := by
        rw [tendsto_pi_nhds]
        intro u
        cases u with
        | none =>
          simp only [wSeq, Option.elim'_none, hs0]
          have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact h1.congr fun k ↦ (one_div _).symm
        | some i =>
          simp only [wSeq, Option.elim'_some]
          exact tendsto_const_nhds
      have hcont_sum : ∀ (s : Finset (Option (Fin r)))
          (g : Option (Fin r) → (Option (Fin r) → ℝ) → ℝ),
          (∀ i ∈ s, Continuous (g i)) → Continuous (fun w ↦ ∑ i ∈ s, g i w) := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hg a (Finset.mem_insert_self a s)).add
            (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
      have hq_cont : Continuous (fun w : Option (Fin r) → ℝ ↦
          w ⬝ᵥ (M_opt.map (eval t)).mulVec w) := by
        simp only [dotProduct, Matrix.mulVec]
        refine hcont_sum Finset.univ _ fun u _ ↦ (continuous_apply u).mul ?_
        exact hcont_sum Finset.univ _ fun v _ ↦ continuous_const.mul (continuous_apply v)
      refine ge_of_tendsto (hq_cont.tendsto xOpt |>.comp hw_tend) ?_
      filter_upwards with k
      exact hquad_w (1 / ((k : ℝ) + 1)) (by positivity)
    · have hex_eq : Option.elim' (xOpt none) (fun i ↦ xOpt (some i)) = xOpt := by
        ext u; cases u <;> rfl
      simpa only [hex_eq] using hquad_w (xOpt none) hs0
  obtain ⟨V, hMV, hV_deg⟩ := exists_transpose_mul_self_of_posSemidef_eval hM_symm hM_psd
  let h : Fin (2 * (r + 1)) → MvPolynomial (Option (Fin r)) ℝ :=
    fun k ↦ ∑ p : Fin (r + 1), liftPolyNone (V k p) * zVec (eOpt p)
  have hf_eq : f = ∑ k : Fin (2 * (r + 1)), h k ^ 2 := by
    rw [hf_quad]
    have hsum_opt : ∑ u : Option (Fin r), ∑ v : Option (Fin r),
          liftPolyNone (M_opt u v) * zVec u * zVec v =
        ∑ p : Fin (r + 1), ∑ q : Fin (r + 1),
          liftPolyNone (M p q) * zVec (eOpt p) * zVec (eOpt q) := by
      refine (Fintype.sum_equiv eOpt _ _ fun p ↦ ?_).symm
      exact Fintype.sum_equiv eOpt _ _ fun q ↦ rfl
    rw [hsum_opt, hMV]
    have hlhs : (∑ p : Fin (r + 1), ∑ q : Fin (r + 1),
          liftPolyNone ((Vᵀ * V) p q) * zVec (eOpt p) * zVec (eOpt q)) =
        ∑ p : Fin (r + 1), ∑ q : Fin (r + 1), ∑ k : Fin (2 * (r + 1)),
          liftPolyNone (V k p) * liftPolyNone (V k q) * zVec (eOpt p) * zVec (eOpt q) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul, Finset.sum_mul]
    have hrhs : (∑ k : Fin (2 * (r + 1)), h k ^ 2) =
        ∑ k : Fin (2 * (r + 1)), ∑ p : Fin (r + 1), ∑ q : Fin (r + 1),
          liftPolyNone (V k p) * zVec (eOpt p) * (liftPolyNone (V k q) * zVec (eOpt q)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [h, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hlhs, hrhs, Finset.sum_comm]
    conv_lhs =>
      arg 2; ext q
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hh_supp : ∀ (k : Fin (2 * (r + 1))) (α : Option (Fin r) →₀ ℕ),
      α ∈ (h k).support → 2 * α none ≤ m ∧ ∑ j : Fin r, α (some j) ≤ 1 := by
    intro k α hα
    have hmem := MvPolynomial.support_sum hα
    rw [Finset.mem_biUnion] at hmem
    obtain ⟨p, -, hp_supp⟩ := hmem
    have hdeg_p : 2 * (V k p).natDegree ≤ m :=
      (hV_deg k p).trans (hM_diag_deg p)
    cases hp_opt : eOpt p with
    | none =>
      rw [hp_opt] at hp_supp
      simp only [zVec, Option.elim'_none, mul_one] at hp_supp
      obtain ⟨h1, h2⟩ := support_liftPolyNone (V k p) hp_supp
      exact ⟨(Nat.mul_le_mul_left 2 h1).trans hdeg_p, by simp [h2]⟩
    | some i =>
      rw [hp_opt] at hp_supp
      simp only [zVec, Option.elim'_some] at hp_supp
      have hmul := MvPolynomial.support_mul _ _ hp_supp
      rw [Finset.mem_add] at hmul
      obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := hmul
      obtain ⟨h1, h2⟩ := support_liftPolyNone (V k p) hα₁
      have hX_supp : α₂ = Finsupp.single (some i) 1 := by
        rw [MvPolynomial.X] at hα₂
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα₂)
      subst hX_supp
      refine ⟨?_, ?_⟩
      · have hs_none : (Finsupp.single (some i) 1 : Option (Fin r) →₀ ℕ) none = 0 := by simp
        simp only [Finsupp.coe_add, Pi.add_apply, hs_none, add_zero]
        exact (Nat.mul_le_mul_left 2 h1).trans hdeg_p
      · have hsum_s : ∑ j : Fin r,
            ((α₁ + Finsupp.single (some i) 1 : Option (Fin r) →₀ ℕ) (some j)) = 1 := by
          rw [Finset.sum_eq_single i]
          · simp [h2 i]
          · intro j _ hji
            have hne_opt : (some j : Option (Fin r)) ≠ some i :=
              (Option.some_injective _).ne hji
            have hs0 : (Finsupp.single (some i) 1 : Option (Fin r) →₀ ℕ) (some j) = 0 :=
              Finsupp.single_eq_of_ne hne_opt
            simp [h2 j, hs0]
          · intro h; exact False.elim (h (Finset.mem_univ i))
        exact hsum_s.le
  refine ⟨h, hf_eq, fun k α hα ↦ (hh_supp k α hα).1, fun k α hα ↦ (hh_supp k α hα).2, fun k ↦ ?_⟩
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun α hα ↦ ?_
  obtain ⟨h1, h2⟩ := hh_supp k α hα
  have hdeg_eq : (α.sum fun _ e ↦ e) = α none + ∑ j : Fin r, α (some j) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_option]
  rw [hdeg_eq]
  omega

/-- Every nonnegative polynomial `f : MvPolynomial (Option (Fin r)) ℝ` of degree at most `m` in
`none` and total degree at most `2` in `some ·` is a bounded-degree sum of squares of half-degree
`m / 2 + 1`. -/
theorem isBoundedDegreeSOS_of_deg_y2_le_two {r m : ℕ}
    {f : MvPolynomial (Option (Fin r)) ℝ}
    (hdeg₁ : ∀ α ∈ f.support, α none ≤ m)
    (hdeg₂ : ∀ α ∈ f.support, ∑ j : Fin r, α (some j) ≤ 2)
    (hnonneg : ∀ (y₁ : ℝ) (y₂ : Fin r → ℝ),
      0 ≤ MvPolynomial.eval (Option.elim' y₁ y₂) f) :
    IsBoundedDegreeSOS (m / 2 + 1) f := by
  obtain ⟨h, hf_eq, -, -, htot⟩ := exists_sos_of_deg_y2_le_two hdeg₁ hdeg₂ hnonneg
  exact ⟨2 * (r + 1), h, htot, hf_eq⟩

/-- Every nonnegative polynomial `f : MvPolynomial (Option (Fin r)) ℝ` of degree at most `m` in
`none` and total degree at most `2` in `some ·` is a sum of squares (`IsSumSq f`). -/
theorem isSumSq_of_deg_y2_le_two {r m : ℕ}
    {f : MvPolynomial (Option (Fin r)) ℝ}
    (hdeg₁ : ∀ α ∈ f.support, α none ≤ m)
    (hdeg₂ : ∀ α ∈ f.support, ∑ j : Fin r, α (some j) ≤ 2)
    (hnonneg : ∀ (y₁ : ℝ) (y₂ : Fin r → ℝ),
      0 ≤ MvPolynomial.eval (Option.elim' y₁ y₂) f) :
    IsSumSq f :=
  (isBoundedDegreeSOS_of_deg_y2_le_two hdeg₁ hdeg₂ hnonneg).isSumSq

end ChoiLamReznickBidegree

/-! ### Positive and negative `2 × 2` polynomial matrix witnesses -/

section Witnesses

/-- Positive `2 × 2` symmetric polynomial matrix witness `[[X^2 + 1, X], [X, X^2 + 1]]`. -/
noncomputable def witnessPosMat : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  Matrix.of fun i j ↦ if i = j then X ^ 2 + 1 else X

/-- Definitional formula for `Optimization.SumOfSquares.witnessPosMat`. -/
theorem witnessPosMat_def :
    witnessPosMat = Matrix.of fun i j ↦ if i = j then X ^ 2 + 1 else X := rfl

@[simp] lemma witnessPosMat_apply (i j : Fin 2) :
    witnessPosMat i j = if i = j then X ^ 2 + 1 else X := rfl

/-- `witnessPosMat` is symmetric. -/
theorem witnessPosMat_isSymm : witnessPosMat.IsSymm := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- `witnessPosMat` evaluates to a positive semidefinite matrix at every `t : ℝ`. -/
theorem posSemidef_eval_witnessPosMat (t : ℝ) :
    (witnessPosMat.map (eval t)).PosSemidef := by
  have hherm : (witnessPosMat.map (eval t)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [star_trivial]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.map_apply, witnessPosMat_apply,
    Fin.isValue, ↓reduceIte, eval_add, eval_pow, eval_X, eval_one]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h01, h10, ↓reduceIte, eval_X]
  have hsq : x 0 * ((t ^ 2 + 1) * x 0 + t * x 1) + x 1 * (t * x 0 + (t ^ 2 + 1) * x 1) =
      (t * x 0 + x 1) ^ 2 + x 0 ^ 2 + (t * x 1) ^ 2 := by ring
  rw [hsq]
  positivity

/-- `witnessPosMat` admits an explicit degree-bounded factorization `Vᵀ * V`. -/
theorem exists_transpose_mul_self_witnessPosMat :
    ∃ V : Matrix (Fin 4) (Fin 2) ℝ[X],
      witnessPosMat = Vᵀ * V ∧
      ∀ (k : Fin 4) (j : Fin 2), 2 * (V k j).natDegree ≤ (witnessPosMat j j).natDegree :=
  exists_transpose_mul_self_of_posSemidef_eval witnessPosMat_isSymm posSemidef_eval_witnessPosMat

/-- Negative `2 × 2` symmetric polynomial matrix witness `[[X^2 - 1, 0], [0, 1]]`, which takes
negative `(0, 0)`-entry at `t = 0`. -/
noncomputable def witnessNegMat : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then X ^ 2 - 1
    else if i = 1 ∧ j = 1 then 1
    else 0

/-- Definitional formula for `Optimization.SumOfSquares.witnessNegMat`. -/
theorem witnessNegMat_def :
    witnessNegMat = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then X ^ 2 - 1
      else if i = 1 ∧ j = 1 then 1
      else 0 := rfl

@[simp] lemma witnessNegMat_apply (i j : Fin 2) :
    witnessNegMat i j =
      if i = 0 ∧ j = 0 then X ^ 2 - 1
      else if i = 1 ∧ j = 1 then 1
      else 0 := rfl

/-- `witnessNegMat` cannot be factored as `Vᵀ * V` over `ℝ[X]` for any row dimension `s : ℕ`. -/
theorem not_exists_transpose_mul_self_witnessNegMat :
    ¬ ∃ (s : ℕ) (V : Matrix (Fin s) (Fin 2) ℝ[X]), witnessNegMat = Vᵀ * V := by
  rintro ⟨s, V, hEq⟩
  have h00 := congrArg (eval (0 : ℝ)) (congrFun (congrFun hEq 0) 0)
  simp only [witnessNegMat_apply, and_self, ↓reduceIte, eval_sub, eval_pow, eval_X, eval_one,
    Matrix.mul_apply, Matrix.transpose_apply] at h00
  have hrhs_nn : 0 ≤ (∑ k : Fin s, V k 0 * V k 0).eval 0 := by
    change 0 ≤ (evalRingHom (0 : ℝ)) _
    rw [map_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    change 0 ≤ (V k 0 * V k 0).eval 0
    rw [eval_mul]
    exact mul_self_nonneg _
  norm_num at h00
  linarith

end Witnesses

end Optimization.SumOfSquares
