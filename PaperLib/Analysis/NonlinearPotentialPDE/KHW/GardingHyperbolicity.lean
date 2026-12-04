/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianCone

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Line Polynomials and Gårding Hyperbolicity of $S_k$

Algebraic properties of the affine line polynomial $t \mapsto S_k(t A + B)$, continuity of
$S_k : M_N(\mathbb{C}) \to \mathbb{C}$, and Gårding's hyperbolicity theorem: for $1 \le k \le N$,
$A \in \Gamma_k$, and real symmetric $B$, the polynomial $t \mapsto S_k(t A + B)$ splits completely
over $\mathbb{R}$.

## Main declarations

* `TauCeti.PDE.linePolyR`, `TauCeti.PDE.map_linePolyR`, `TauCeti.PDE.eval_linePolyR`,
  `TauCeti.PDE.natDegree_linePolyR_le`, `TauCeti.PDE.coeff_linePolyR_self`,
  `TauCeti.PDE.natDegree_linePolyR_eq`, `TauCeti.PDE.leadingCoeff_linePolyR`.
* `TauCeti.PDE.continuous_elemSymmMatrixR_complex`.
* `TauCeti.PDE.linePolyR_one_eq_sum`, `TauCeti.PDE.splits_linePoly_one`,
  `TauCeti.PDE.splits_linePoly_of_isStrictKAdmissible`.

## Source correspondence

* L. Gårding (1959), J. Math. Mech. 8, 957–965;
  D. A. Labutin (2002), Duke Math. J. 111, 1–49;
  N. C. Phuc & I. E. Verbitsky (2008), Ann. of Math. 168, 859–914.
-/

public section

noncomputable section

open Filter Matrix Polynomial Set
open scoped Matrix Matrix.Norms.Operator Topology

namespace TauCeti.PDE

/-! ### 1. Line Polynomials and Continuity over $\mathbb{C}$ -/

section LinePolynomial

variable {N : ℕ}

private lemma coeff_finset_sum_poly {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  map_sum (Polynomial.lcoeff R m) f s

/-- The univariate polynomial $t \mapsto S_k(t A + B)$ over an arbitrary commutative ring $R$. -/
def linePolyR {R : Type*} [CommRing R] (k : ℕ) (A B : Matrix (Fin N) (Fin N) R) : R[X] :=
  elemSymmMatrixR k ((Polynomial.X : R[X]) • A.map Polynomial.C + B.map Polynomial.C)

theorem linePolyR_def {R : Type*} [CommRing R] (k : ℕ) (A B : Matrix (Fin N) (Fin N) R) :
    linePolyR k A B =
      elemSymmMatrixR k ((Polynomial.X : R[X]) • A.map Polynomial.C + B.map Polynomial.C) := (rfl)

theorem map_linePolyR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ)
    (A B : Matrix (Fin N) (Fin N) R) :
    (linePolyR k A B).map f = linePolyR k (A.map f) (B.map f) := by
  change (Polynomial.mapRingHom f)
    (elemSymmMatrixR k ((Polynomial.X : R[X]) • A.map Polynomial.C + B.map Polynomial.C)) = _
  rw [map_elemSymmMatrixR]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.map_apply]

@[simp]
theorem eval_linePolyR {R : Type*} [CommRing R] (k : ℕ) (A B : Matrix (Fin N) (Fin N) R) (w : R) :
    (linePolyR k A B).eval w = elemSymmMatrixR k (w • A + B) := by
  change (Polynomial.evalRingHom w)
    (elemSymmMatrixR k ((Polynomial.X : R[X]) • A.map Polynomial.C + B.map Polynomial.C)) = _
  rw [map_elemSymmMatrixR]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]

theorem coeff_zero_linePolyR {R : Type*} [CommRing R] (k : ℕ) (A B : Matrix (Fin N) (Fin N) R) :
    (linePolyR k A B).coeff 0 = elemSymmMatrixR k B := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_linePolyR, zero_smul, zero_add]

private lemma infinite_compl_zero {K : Type*} [Field K] [CharZero K] :
    (Set.univ \ ({0} : Set K)).Infinite :=
  Set.Infinite.sdiff Set.infinite_univ (Set.finite_singleton 0)

theorem natDegree_linePolyR_le {K : Type*} [Field K] [CharZero K] (k : ℕ)
    (A B : Matrix (Fin N) (Fin N) K) :
    (linePolyR k A B).natDegree ≤ k := by
  set p : K[X] := linePolyR k A B
  set q : K[X] := linePolyR k B A
  set d : ℕ := max k p.natDegree
  let prev : K[X] := ∑ j ∈ Finset.range (d + 1), C (p.coeff j) * X ^ (d - j)
  have heval : ∀ t : K, t ≠ 0 → prev.eval t = (X ^ (d - k) * q).eval t := fun t ht ↦ by
    have hprev : prev.eval t = t ^ d * p.eval t⁻¹ := by
      simp only [prev, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right k p.natDegree)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [inv_pow]
      have hsplit : t ^ d = t ^ (d - j) * t ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjd]
      rw [hsplit]
      field_simp [ht]
    rw [hprev, eval_linePolyR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      eval_linePolyR]
    have hmat : t⁻¹ • A + B = t⁻¹ • (A + t • B) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [hmat, elemSymmMatrixR_smul, inv_pow]
    have hdk : k ≤ d := le_max_left k p.natDegree
    have hsplit : t ^ d = t ^ (d - k) * t ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hdk]
    rw [hsplit, add_comm (t • B) A]
    field_simp [ht]
  have hpoly : prev = X ^ (d - k) * q := by
    classical
    by_contra hne
    have hsub_ne : prev - X ^ (d - k) * q ≠ 0 := sub_ne_zero.mpr hne
    have hroots : Set.univ \ ({0} : Set K) ⊆ ((prev - X ^ (d - k) * q).roots.toFinset : Set K) := by
      intro t ht
      have ht0 : t ≠ 0 := by simpa using ht.2
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne,
        Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
      exact heval t ht0
    exact infinite_compl_zero ((Finset.finite_toSet _).subset hroots)
  by_contra hgt
  have hk_lt : k < p.natDegree := Nat.lt_of_not_ge hgt
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hk_lt
  have hd_eq : d = p.natDegree := max_eq_right hk_lt.le
  have hcoeff0_lhs : prev.coeff 0 = p.coeff d := by
    rw [coeff_finset_sum_poly]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single d]
    · simp
    · intro j hj hjd
      have hle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpos : 0 ≠ d - j := by omega
      simp [hpos]
    · intro hd_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd_mem
  have hcoeff0_rhs : (X ^ (d - k) * q).coeff 0 = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    have hpos : 0 < d - k := by omega
    simp [Nat.not_le.mpr hpos]
  have hlead0 : p.coeff p.natDegree = 0 := by
    rw [← hd_eq, ← hcoeff0_lhs, hpoly, hcoeff0_rhs]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hlead0

theorem coeff_linePolyR_self {K : Type*} [Field K] [CharZero K] (k : ℕ)
    (A B : Matrix (Fin N) (Fin N) K) :
    (linePolyR k A B).coeff k = elemSymmMatrixR k A := by
  set p : K[X] := linePolyR k A B
  set q : K[X] := linePolyR k B A
  have hdeg : p.natDegree ≤ k := natDegree_linePolyR_le k A B
  let prev : K[X] := ∑ j ∈ Finset.range (k + 1), C (p.coeff j) * X ^ (k - j)
  have heval : ∀ t : K, t ≠ 0 → prev.eval t = q.eval t := fun t ht ↦ by
    have hprev : prev.eval t = t ^ k * p.eval t⁻¹ := by
      simp only [prev, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [inv_pow]
      have hsplit : t ^ k = t ^ (k - j) * t ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjk]
      rw [hsplit]
      field_simp [ht]
    rw [hprev, eval_linePolyR, eval_linePolyR]
    have hmat : t⁻¹ • A + B = t⁻¹ • (A + t • B) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [hmat, elemSymmMatrixR_smul, inv_pow, add_comm (t • B) A]
    field_simp [ht]
  have hpoly : prev = q := by
    classical
    by_contra hne
    have hsub_ne : prev - q ≠ 0 := sub_ne_zero.mpr hne
    have hroots : Set.univ \ ({0} : Set K) ⊆ ((prev - q).roots.toFinset : Set K) := by
      intro t ht
      have ht0 : t ≠ 0 := by simpa using ht.2
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne,
        Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
      exact heval t ht0
    exact infinite_compl_zero ((Finset.finite_toSet _).subset hroots)
  have hcoeff0_lhs : prev.coeff 0 = p.coeff k := by
    rw [coeff_finset_sum_poly]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpos : 0 ≠ k - j := by omega
      simp [hpos]
    · intro hk_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk_mem
  rw [← hcoeff0_lhs, hpoly, coeff_zero_linePolyR]

theorem natDegree_linePolyR_eq {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {A B : Matrix (Fin N) (Fin N) K} (hA : elemSymmMatrixR k A ≠ 0) :
    (linePolyR k A B).natDegree = k :=
  le_antisymm (natDegree_linePolyR_le k A B)
    (Polynomial.le_natDegree_of_ne_zero (by rwa [coeff_linePolyR_self]))

theorem leadingCoeff_linePolyR {K : Type*} [Field K] [CharZero K] {k : ℕ}
    {A B : Matrix (Fin N) (Fin N) K} (hA : elemSymmMatrixR k A ≠ 0) :
    (linePolyR k A B).leadingCoeff = elemSymmMatrixR k A := by
  rw [Polynomial.leadingCoeff, natDegree_linePolyR_eq hA, coeff_linePolyR_self]

/-- Continuity of $S_k : M_N(\mathbb{C}) \to \mathbb{C}$ (with the product topology on matrices). -/
theorem continuous_elemSymmMatrixR_complex (k : ℕ) :
    Continuous (elemSymmMatrixR (R := ℂ) (N := N) k) := by
  by_cases hk : k ≤ N
  · let v : Fin (N + 1) → ℂ := fun i ↦ (i : ℂ)
    let V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.vandermonde v
    have hv_inj : Function.Injective v := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
    have hV_ne : V.det ≠ 0 := by
      rw [Matrix.det_vandermonde_ne_zero_iff]
      exact hv_inj
    let W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := V⁻¹
    have hWV : W * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV_ne)
    have hdet_cont : ∀ s : ℂ, Continuous fun M : Matrix (Fin N) (Fin N) ℂ ↦
        (1 + s • M).det := fun s ↦ by
      have hM : Continuous fun M : Matrix (Fin N) (Fin N) ℂ ↦ 1 + s • M := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact continuous_const.add
          (continuous_const.mul ((continuous_apply j).comp (continuous_apply i)))
      have hdet : Continuous (Matrix.det : Matrix (Fin N) (Fin N) ℂ → ℂ) := by
        have hdet_eq : (Matrix.det : Matrix (Fin N) (Fin N) ℂ → ℂ) =
            fun M ↦ ∑ σ : Equiv.Perm (Fin N),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, M (σ i) i := by
          funext M
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ ↦ by simp only [Units.smul_def, zsmul_eq_mul]
        rw [hdet_eq]
        refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul ?_
        refine continuous_finsetProd _ fun i _ ↦ ?_
        exact (continuous_apply i).comp (continuous_apply (σ i))
      exact hdet.comp hM
    have hrepr : elemSymmMatrixR (R := ℂ) (N := N) k =
        fun M ↦ ∑ i : Fin (N + 1), W ⟨k, Nat.lt_succ_of_le hk⟩ i * (1 + v i • M).det := by
      funext M
      have hdet_eq : ∀ i : Fin (N + 1),
          (1 + v i • M).det = ∑ j : Fin (N + 1), V i j * elemSymmMatrixR (j : ℕ) M := fun i ↦ by
        rw [det_one_add_smul_eq, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [V, Matrix.vandermonde_apply, mul_comm]
      calc elemSymmMatrixR k M
          = ∑ j : Fin (N + 1), (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
              ⟨k, Nat.lt_succ_of_le hk⟩ j * elemSymmMatrixR (j : ℕ) M := by
            simp [Matrix.one_apply]
        _ = ∑ j : Fin (N + 1),
              (∑ i : Fin (N + 1), W ⟨k, Nat.lt_succ_of_le hk⟩ i * V i j) *
                elemSymmMatrixR (j : ℕ) M := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hij : (W * V) ⟨k, Nat.lt_succ_of_le hk⟩ j =
                (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) ⟨k, Nat.lt_succ_of_le hk⟩ j := by
              rw [hWV]
            simpa [Matrix.mul_apply] using congrArg (· * elemSymmMatrixR (j : ℕ) M) hij.symm
        _ = ∑ i : Fin (N + 1), W ⟨k, Nat.lt_succ_of_le hk⟩ i *
              ∑ j : Fin (N + 1), V i j * elemSymmMatrixR (j : ℕ) M := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ i : Fin (N + 1), W ⟨k, Nat.lt_succ_of_le hk⟩ i * (1 + v i • M).det := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hdet_eq i]
    rw [hrepr]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hdet_cont (v i))
  · have hzero : elemSymmMatrixR (R := ℂ) (N := N) k = fun _ ↦ 0 :=
      funext fun M ↦ elemSymmMatrixR_of_gt (Nat.lt_of_not_ge hk) M
    rw [hzero]
    exact continuous_const

end LinePolynomial

/-! ### 2. Gårding Hyperbolicity -/

section GardingHyperbolicity

variable {N : ℕ}

/-- Explicit expansion of $t \mapsto S_k(t I + X)$ for $k \le N$. -/
theorem linePolyR_one_eq_sum {k : ℕ} (hkN : k ≤ N) (X : Matrix (Fin N) (Fin N) ℝ) :
    linePolyR k (1 : Matrix (Fin N) (Fin N) ℝ) X =
      ∑ j ∈ Finset.range (k + 1),
        C ((((N - j).choose (k - j) : ℕ) : ℝ) * elemSymmMatrix j X) * Polynomial.X ^ (k - j) := by
  set p := linePolyR k (1 : Matrix (Fin N) (Fin N) ℝ) X
  set q := ∑ j ∈ Finset.range (k + 1),
    C ((((N - j).choose (k - j) : ℕ) : ℝ) * elemSymmMatrix j X) * Polynomial.X ^ (k - j)
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hall : ∀ t : ℝ, (p - q).eval t = 0 := fun t ↦ by
    rw [Polynomial.eval_sub, sub_eq_zero]
    simp only [p, q, eval_linePolyR, elemSymmMatrixR_real, add_comm (t • (1 : Matrix _ _ ℝ)) X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [kw_elemSymm_add_smul_one hkN]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hroots : (Set.univ : Set ℝ) ⊆ ((p - q).roots.toFinset : Set ℝ) := fun t _ ↦ by
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne,
      Polynomial.IsRoot]
    exact hall t
  exact Set.infinite_univ ((Finset.finite_toSet _).subset hroots)

private lemma coeff_prod_X_add_C_sum (v : Fin N → ℝ) {m : ℕ} (hm : m ≤ N) :
    (∏ i : Fin N, (Polynomial.X + C (v i))).coeff m =
      (Finset.univ.powersetCard (N - m)).sum fun t ↦ t.prod v := by
  set s : Multiset ℝ := Finset.univ.val.map fun i ↦ -v i
  have hcard : Multiset.card s = N := by simp [s]
  have hprod : (∏ i : Fin N, (Polynomial.X + C (v i))) =
      (s.map fun a ↦ Polynomial.X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod]
    simp [s, Function.comp_def, sub_neg_eq_add]
  rw [hprod, Multiset.prod_X_sub_C_coeff s (by omega), hcard]
  have hs_esymm : s.esymm (N - m) =
      (-1 : ℝ) ^ (N - m) * (Finset.univ.powersetCard (N - m)).sum fun t ↦ t.prod v := by
    rw [Finset.esymm_map_val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htcard : t.card = N - m := (Finset.mem_powersetCard.mp ht).2
    rw [← htcard, Finset.prod_neg]
  rw [hs_esymm, ← mul_assoc, ← mul_pow]
  simp

/-- For real symmetric $X$ and $k \le N$, $(N - k)!\, S_k(t I + X)$ equals the $(N - k)$-th
derivative of $\prod_i (t + \lambda_i(X))$. -/
theorem C_factorial_mul_linePolyR_one_eq_iterate_derivative {k : ℕ} (hkN : k ≤ N)
    {X : Matrix (Fin N) (Fin N) ℝ} (hX : X.IsHermitian) :
    C (((N - k).factorial : ℝ)) * linePolyR k (1 : Matrix (Fin N) (Fin N) ℝ) X =
      Polynomial.derivative^[N - k] (∏ i : Fin N, (Polynomial.X + C (hX.eigenvalues i))) := by
  ext m
  rw [Polynomial.coeff_C_mul, linePolyR_one_eq_sum hkN, coeff_finset_sum_poly,
    Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hm : m ≤ k
  · have hmN : m + (N - k) ≤ N := by omega
    rw [Finset.sum_eq_single (k - m)]
    · have hkm : k - (k - m) = m := Nat.sub_sub_self hm
      have hNkm : N - (m + (N - k)) = k - m := by omega
      have hNsub : N - (k - m) = m + (N - k) := by omega
      rw [hkm]
      simp only [↓reduceIte, mul_one]
      rw [coeff_prod_X_add_C_sum hX.eigenvalues hmN, hNkm,
        ← elemSymmMatrix_eq_esymm_eigenvalues hX (k - m)]
      have hch : (N - k).factorial * (m + (N - k)).choose m =
          (m + (N - k)).descFactorial (N - k) := by
        have h2 := Nat.descFactorial_eq_factorial_mul_choose (m + (N - k)) (N - k)
        have hsym : (m + (N - k)).choose (N - k) = (m + (N - k)).choose m := by
          rw [← Nat.choose_symm (show N - k ≤ m + (N - k) by omega)]
          simp
        rw [hsym] at h2
        omega
      rw [hNsub, ← mul_assoc, ← Nat.cast_mul, hch]
    · intro j hj hne
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne' : m ≠ k - j := by omega
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · have hsum0 : ∑ j ∈ Finset.range (k + 1),
        (((N - j).choose (k - j) : ℕ) : ℝ) * elemSymmMatrix j X *
          (if m = k - j then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hne : m ≠ k - j := by omega
        simp [hne]
    rw [hsum0, mul_zero]
    have hdeg : (∏ i : Fin N, (Polynomial.X + C (hX.eigenvalues i))).natDegree ≤ N := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simp
    have hgt : (∏ i : Fin N, (Polynomial.X + C (hX.eigenvalues i))).natDegree < m + (N - k) :=
      lt_of_le_of_lt hdeg (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

/-- For every real symmetric $X$ and $k \le N$, $t \mapsto S_k(t I + X)$ splits over $\mathbb{R}$.
-/
theorem splits_linePoly_one {k : ℕ} (hkN : k ≤ N) {X : Matrix (Fin N) (Fin N) ℝ}
    (hX : X.IsHermitian) :
    (linePolyR k (1 : Matrix (Fin N) (Fin N) ℝ) X).Splits := by
  have hprod_splits : (∏ i : Fin N, (Polynomial.X + C (hX.eigenvalues i))).Splits :=
    Polynomial.Splits.prod fun i _ ↦ by
      rw [← sub_neg_eq_add, ← map_neg]
      exact Polynomial.Splits.X_sub_C (-hX.eigenvalues i)
  have hder_splits :
      (Polynomial.derivative^[N - k]
        (∏ i : Fin N, (Polynomial.X + C (hX.eigenvalues i)))).Splits :=
    splits_iterate_derivative_of_splits hprod_splits (N - k)
  rw [← C_factorial_mul_linePolyR_one_eq_iterate_derivative hkN hX] at hder_splits
  have hfac_ne : (((N - k).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have heq : linePolyR k (1 : Matrix (Fin N) (Fin N) ℝ) X =
      C (((N - k).factorial : ℝ)⁻¹) *
        (C (((N - k).factorial : ℝ)) * linePolyR k (1 : Matrix (Fin N) (Fin N) ℝ) X) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hfac_ne, map_one, one_mul]
  rw [heq]
  exact (Polynomial.Splits.C _).mul hder_splits

private lemma splits_of_complex_roots_real {p : ℝ[X]} (hp : p ≠ 0)
    (hreal : ∀ w : ℂ, (p.map (algebraMap ℝ ℂ)).eval w = 0 → w.im = 0) :
    p.Splits := by
  set q : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hq_splits : q.Splits := IsAlgClosed.splits q
  have hq_eq : q = C q.leadingCoeff * (q.roots.map fun w ↦ Polynomial.X - C w).prod :=
    hq_splits.eq_prod_roots
  have hq_lead : q.leadingCoeff = algebraMap ℝ ℂ p.leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective]
  have hq0 : q ≠ 0 := by
    intro h0
    apply hp
    exact Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      (by simpa [q] using h0)
  let p₀ : ℝ[X] := C p.leadingCoeff * (q.roots.map fun w ↦ Polynomial.X - C w.re).prod
  have hp₀_map : p₀.map (algebraMap ℝ ℂ) = q := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [hq_eq, hq_lead]
    congr 1
    congr 1
    refine Multiset.map_congr rfl fun w hw ↦ ?_
    have hroot : q.eval w = 0 := (Polynomial.mem_roots hq0).mp hw
    have him : w.im = 0 := hreal w hroot
    have hweq : ((w.re : ℝ) : ℂ) = w := Complex.ext rfl (by simp [him])
    simp [hweq]
  have hpp₀ : p = p₀ :=
    Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective hp₀_map.symm
  rw [hpp₀]
  refine (Polynomial.Splits.C _).mul (Polynomial.Splits.multisetProd fun f hf ↦ ?_)
  rcases Multiset.mem_map.mp hf with ⟨w, _, rfl⟩
  exact Polynomial.Splits.X_sub_C w.re

private lemma multiset_norm_prod (m : Multiset ℂ) : ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih]

private lemma multiset_prod_le_prod {ι : Type*} (m : Multiset ι) (f g : ι → ℝ)
    (hf : ∀ a ∈ m, 0 ≤ f a) (hfg : ∀ a ∈ m, f a ≤ g a) :
    (m.map f).prod ≤ (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha0 : 0 ≤ f a := hf a (Multiset.mem_cons_self a m)
    have hag : f a ≤ g a := hfg a (Multiset.mem_cons_self a m)
    have hm0 : 0 ≤ (m.map f).prod := Multiset.prod_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact hf b (Multiset.mem_cons_of_mem hb)
    have hmle : (m.map f).prod ≤ (m.map g).prod :=
      ih (fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb))
        (fun b hb ↦ hfg b (Multiset.mem_cons_of_mem hb))
    exact mul_le_mul hag hmle hm0 (ha0.trans hag)

private lemma linePolyR_one_roots_neg {k : ℕ} (hkN : k ≤ N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsStrictKAdmKW k A) :
    ∀ r ∈ (linePolyR k (1 : Matrix (Fin N) (Fin N) ℝ) A).roots, r < 0 := by
  have hA' := (isStrictKAdmKW_iff k A).mp hA
  set p := linePolyR k (1 : Matrix (Fin N) (Fin N) ℝ) A
  have hlead : elemSymmMatrixR k (1 : Matrix (Fin N) (Fin N) ℝ) ≠ 0 := by
    rw [elemSymmMatrixR_real, elemSymmMatrix_one_matrix]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne'
  have hp0 : p ≠ 0 := fun h ↦ by
    have hcoeff : p.coeff k = elemSymmMatrixR k (1 : Matrix (Fin N) (Fin N) ℝ) :=
      coeff_linePolyR_self k (1 : Matrix (Fin N) (Fin N) ℝ) A
    rw [h, Polynomial.coeff_zero] at hcoeff
    exact hlead hcoeff.symm
  intro r hr
  by_contra hge
  push Not at hge
  have hroot : p.eval r = 0 := (Polynomial.mem_roots hp0).mp hr
  have heval : p.eval r = elemSymmMatrix k (A + r • 1) := by
    rw [eval_linePolyR, elemSymmMatrixR_real, add_comm (r • 1) A]
  have hpos : 0 < elemSymmMatrix k (A + r • 1) := by
    rcases eq_or_lt_of_le hge with rfl | hrpos
    · rw [zero_smul, add_zero]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · exact hA'.2 k (by omega) le_rfl
    · have hstr := (isStrictKAdmKW_iff k _).mp
        (isStrictKAdmissibleMatrix_add_smul_one hkN hA.isKAdmissibleMatrix hrpos)
      by_cases hk0 : k = 0
      · subst hk0; simp
      · exact hstr.2 k (by omega) le_rfl
  linarith

private lemma linePolyR_one_complex_ne_zero_of_re_nonneg {k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A)
    {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    elemSymmMatrixR k (ζ • A.map (algebraMap ℝ ℂ) + 1) ≠ 0 := by
  have hA' := (isStrictKAdmKW_iff k A).mp hA
  have h1C : (1 : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  by_cases hζ0 : ζ = 0
  · subst hζ0
    rw [zero_smul, zero_add, ← h1C, ← map_elemSymmMatrixR, elemSymmMatrixR_real,
      elemSymmMatrix_one_matrix]
    exact Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne')
  · set A_C := A.map (algebraMap ℝ ℂ)
    have hmat : ζ • A_C + 1 = ζ • (ζ⁻¹ • 1 + A_C) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hζ0, one_smul, add_comm]
    rw [hmat, elemSymmMatrixR_smul]
    refine mul_ne_zero (pow_ne_zero k hζ0) ?_
    set p := linePolyR k (1 : Matrix (Fin N) (Fin N) ℝ) A
    have hev : elemSymmMatrixR k (ζ⁻¹ • 1 + A_C) = (p.map (algebraMap ℝ ℂ)).eval ζ⁻¹ := by
      rw [map_linePolyR, h1C, eval_linePolyR]
    rw [hev]
    have hspl : p.Splits := splits_linePoly_one hkN hA'.1
    have hlead : p.leadingCoeff = (Nat.choose N k : ℝ) := by
      have h1ne : elemSymmMatrixR k (1 : Matrix (Fin N) (Fin N) ℝ) ≠ 0 := by
        rw [elemSymmMatrixR_real, elemSymmMatrix_one_matrix]
        exact Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne'
      rw [leadingCoeff_linePolyR h1ne, elemSymmMatrixR_real, elemSymmMatrix_one_matrix]
    rw [hspl.eq_prod_roots, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Polynomial.eval_mul, Polynomial.eval_C, hlead, Polynomial.eval_multiset_prod]
    refine mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne')) ?_
    intro hprod0
    rw [Multiset.prod_eq_zero_iff] at hprod0
    rcases Multiset.mem_map.mp hprod0 with ⟨f, hf, hf0⟩
    rcases Multiset.mem_map.mp hf with ⟨g, hg, rfl⟩
    rcases Multiset.mem_map.mp hg with ⟨r, hr, rfl⟩
    have hrneg : r < 0 := linePolyR_one_roots_neg hkN hA r hr
    have hre : 0 ≤ (ζ⁻¹).re := by
      rw [Complex.inv_re]
      exact div_nonneg hζ (Complex.normSq_nonneg ζ)
    have hre_pos : 0 < (ζ⁻¹ - (r : ℂ)).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hf0
    have hf0' : ζ⁻¹ - (r : ℂ) = 0 := hf0
    have : (ζ⁻¹ - (r : ℂ)).re = 0 := by rw [hf0']; simp
    linarith

private lemma exists_root_upper_half_near {k : ℕ} {c : ℝ} (hc : 0 < c)
    {q : ℂ[X]} (hqdeg : q.natDegree = k) (hqlead : q.leadingCoeff = (c : ℂ))
    {w₁ : ℂ} (hw₁ : 0 < w₁.im) (hsmall : ‖q.eval w₁‖ < c * (w₁.im / 2) ^ k) :
    ∃ α : ℂ, 0 < α.im ∧ q.eval α = 0 := by
  have hspl : q.Splits := IsAlgClosed.splits q
  have hq0 : q ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.leadingCoeff_zero] at hqlead
    exact Complex.ofReal_ne_zero.mpr hc.ne' hqlead.symm
  have hcard : q.roots.card = k := by
    rw [← hqdeg]
    exact hspl.natDegree_eq_card_roots.symm
  have hprod_norm : ‖q.eval w₁‖ = c * (q.roots.map fun α ↦ ‖w₁ - α‖).prod := by
    conv_lhs => rw [hspl.eq_prod_roots]
    rw [hqlead, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, multiset_norm_prod,
      Multiset.map_map, Multiset.map_map]
    congr 1
    congr 1
    refine Multiset.map_congr rfl fun α _ ↦ by simp [Function.comp_def]
  by_contra hno
  push Not at hno
  have hge_each : ∀ α ∈ q.roots, w₁.im / 2 ≤ ‖w₁ - α‖ := fun α hα ↦ by
    have hα_root : q.eval α = 0 := (Polynomial.mem_roots hq0).mp hα
    have hα_im : α.im ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hno α hpos hα_root
    have him_le : w₁.im - α.im ≤ ‖w₁ - α‖ := by
      have h1 : |(w₁ - α).im| ≤ ‖w₁ - α‖ := Complex.abs_im_le_norm (w₁ - α)
      have h2 : (w₁ - α).im = w₁.im - α.im := Complex.sub_im w₁ α
      linarith [le_abs_self (w₁ - α).im]
    linarith
  have hprod_ge : (w₁.im / 2) ^ k ≤ (q.roots.map fun α ↦ ‖w₁ - α‖).prod := by
    calc (w₁.im / 2) ^ k
        = (q.roots.map fun _ ↦ w₁.im / 2).prod := by simp [hcard]
      _ ≤ (q.roots.map fun α ↦ ‖w₁ - α‖).prod :=
          multiset_prod_le_prod q.roots _ _ (fun _ _ ↦ by positivity) hge_each
  have hge : c * (w₁.im / 2) ^ k ≤ ‖q.eval w₁‖ := by
    rw [hprod_norm]
    exact mul_le_mul_of_nonneg_left hprod_ge hc.le
  linarith

private lemma eval_star_real_poly (p : ℝ[X]) (w : ℂ) :
    (p.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ w) =
      starRingEnd ℂ ((p.map (algebraMap ℝ ℂ)).eval w) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
  have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext x; simp
  rw [hcomp]

/-- **Gårding hyperbolicity of $S_k$**: for $1 \le k \le N$, $A \in \Gamma_k$, and real symmetric
$B$, the polynomial $t \mapsto S_k(t A + B)$ splits completely over $\mathbb{R}$. -/
theorem splits_linePoly_of_isStrictKAdmissible {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmKW k A) (hB : B.IsHermitian) :
    (linePolyR k A B).Splits := by
  have hA' := (isStrictKAdmKW_iff k A).mp hA
  set A_C : Matrix (Fin N) (Fin N) ℂ := A.map (algebraMap ℝ ℂ)
  set B_C : Matrix (Fin N) (Fin N) ℂ := B.map (algebraMap ℝ ℂ)
  have hSA_pos : 0 < elemSymmMatrix k A := hA'.2 k hk1 le_rfl
  have hSA_C : elemSymmMatrixR k A_C = (elemSymmMatrix k A : ℂ) := by
    rw [← map_elemSymmMatrixR, elemSymmMatrixR_real]
    rfl
  have hSA_C_ne : elemSymmMatrixR k A_C ≠ 0 := by
    rw [hSA_C]; exact Complex.ofReal_ne_zero.mpr hSA_pos.ne'
  have hp0 : linePolyR k A B ≠ 0 := fun h0 ↦ by
    have h := coeff_linePolyR_self k A B
    rw [h0, Polynomial.coeff_zero, elemSymmMatrixR_real] at h
    exact hSA_pos.ne h
  let Q : ℝ → ℂ[X] := fun t ↦ linePolyR k A_C (B_C + (Complex.I * (t : ℂ)) • 1)
  have hQ_eval : ∀ (t : ℝ) (w : ℂ),
      (Q t).eval w = elemSymmMatrixR k (w • A_C + B_C + (Complex.I * (t : ℂ)) • 1) := fun t w ↦ by
    simp only [Q, eval_linePolyR, add_assoc]
  have hQ_deg : ∀ t : ℝ, (Q t).natDegree = k := fun t ↦ natDegree_linePolyR_eq hSA_C_ne
  have hQ_lead : ∀ t : ℝ, (Q t).leadingCoeff = (elemSymmMatrix k A : ℂ) := fun t ↦ by
    rw [leadingCoeff_linePolyR hSA_C_ne, hSA_C]
  have hQ_cont : Continuous fun p : ℝ × ℂ ↦ (Q p.1).eval p.2 := by
    have heq : (fun p : ℝ × ℂ ↦ (Q p.1).eval p.2) =
        fun p ↦ elemSymmMatrixR k (p.2 • A_C + B_C + (Complex.I * (p.1 : ℂ)) • 1) :=
      funext fun p ↦ hQ_eval p.1 p.2
    rw [heq]
    refine (continuous_elemSymmMatrixR_complex k).comp ?_
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((continuous_snd.mul continuous_const).add continuous_const).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const))
  -- Step 1: For t > 0, Q t has no real roots.
  have hno_real : ∀ {t : ℝ}, 0 < t → ∀ r : ℝ, (Q t).eval (r : ℂ) ≠ 0 := by
    intro t ht r
    rw [hQ_eval]
    set X : Matrix (Fin N) (Fin N) ℝ := r • A + B
    have hX_herm : X.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
        hA'.1, hB]
    have h1C : (1 : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hXC : X.map (algebraMap ℝ ℂ) = (r : ℂ) • A_C + B_C := by
      refine Matrix.ext fun i j ↦ ?_
      simp [X, A_C, B_C, Matrix.map_apply]
    have heq : elemSymmMatrixR k ((r : ℂ) • A_C + B_C + (Complex.I * (t : ℂ)) • 1) =
        ((linePolyR k (1 : Matrix (Fin N) (Fin N) ℝ) X).map (algebraMap ℝ ℂ)).eval
          (Complex.I * (t : ℂ)) := by
      rw [map_linePolyR, h1C, hXC, eval_linePolyR, add_comm]
    rw [heq]
    have hspl := splits_linePoly_one hkN hX_herm
    have hlead1 : elemSymmMatrixR k (1 : Matrix (Fin N) (Fin N) ℝ) ≠ 0 := by
      rw [elemSymmMatrixR_real, elemSymmMatrix_one_matrix]
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne'
    have hlc : (linePolyR k (1 : Matrix (Fin N) (Fin N) ℝ) X).leadingCoeff =
        (Nat.choose N k : ℝ) := by
      rw [leadingCoeff_linePolyR hlead1, elemSymmMatrixR_real, elemSymmMatrix_one_matrix]
    rw [hspl.eq_prod_roots, hlc, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_multiset_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod]
    refine mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne')) ?_
    intro hprod0
    rw [Multiset.prod_eq_zero_iff] at hprod0
    rcases Multiset.mem_map.mp hprod0 with ⟨f, hf, hf0⟩
    rcases Multiset.mem_map.mp hf with ⟨g, hg, rfl⟩
    rcases Multiset.mem_map.mp hg with ⟨ρ, _, rfl⟩
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hf0
    have him := congrArg Complex.im hf0
    simp at him
    linarith
  -- Step 2: There exists T > 0 such that for t ≥ T and w.im ≥ 0, (Q t).eval w ≠ 0.
  have hlarge_T : ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ∀ w : ℂ, 0 ≤ w.im → (Q t).eval w ≠ 0 := by
    let K : Set (ℂ × ℝ) := {p | 0 ≤ p.1.re ∧ 0 ≤ p.2 ∧ ‖p.1‖ + p.2 = 1}
    have hK_sub : K ⊆ Metric.closedBall (0 : ℂ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      intro p hp
      refine ⟨?_, hp.2.1, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]; linarith [hp.2.1, hp.2.2]
      · linarith [norm_nonneg p.1, hp.2.2]
    have hK_closed : IsClosed K := by
      have hKeq : K = {p : ℂ × ℝ | 0 ≤ p.1.re} ∩
          ({p : ℂ × ℝ | 0 ≤ p.2} ∩ {p : ℂ × ℝ | ‖p.1‖ + p.2 = 1}) := by
        ext p; simp [K]
      rw [hKeq]
      refine (isClosed_le continuous_const (Complex.continuous_re.comp continuous_fst)).inter ?_
      refine (isClosed_le continuous_const continuous_snd).inter ?_
      exact isClosed_eq ((continuous_norm.comp continuous_fst).add continuous_snd) continuous_const
    have hK_comp : IsCompact K :=
      ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
    let G : (ℂ × ℝ) × ℂ → ℝ := fun q ↦
      ‖elemSymmMatrixR k (q.1.1 • A_C + (q.1.2 : ℂ) • 1 + q.2 • B_C)‖
    have hG_cont : Continuous G := by
      refine continuous_norm.comp ((continuous_elemSymmMatrixR_complex k).comp ?_)
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((((continuous_fst.comp continuous_fst).mul continuous_const).add
        ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
          continuous_const)).add (continuous_snd.mul continuous_const))
    have hG_pos : ∀ p ∈ K, 0 < G (p, 0) := fun p hp ↦ by
      simp only [G, zero_smul, add_zero, norm_pos_iff]
      rcases eq_or_lt_of_le hp.2.1 with hp20 | hp2pos
      · have hp1_norm : ‖p.1‖ = 1 := by linarith [hp.2.2]
        have hp1_ne : p.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hp1_norm; norm_num at hp1_norm
        rw [← hp20, Complex.ofReal_zero, zero_smul, add_zero, elemSymmMatrixR_smul]
        exact mul_ne_zero (pow_ne_zero k hp1_ne) hSA_C_ne
      · set ζ : ℂ := ((p.2 : ℂ)⁻¹) * p.1
        have hp2C : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp2pos.ne'
        have hmat : p.1 • A_C + (p.2 : ℂ) • 1 = (p.2 : ℂ) • (ζ • A_C + 1) := by
          rw [smul_add, smul_smul]
          simp [ζ, mul_inv_cancel_left₀ hp2C]
        rw [hmat, elemSymmMatrixR_smul]
        refine mul_ne_zero (pow_ne_zero k hp2C) ?_
        have hζre : 0 ≤ ζ.re := by
          have : ζ = ((p.2⁻¹ : ℝ) : ℂ) * p.1 := by simp [ζ]
          rw [this, Complex.re_ofReal_mul]
          exact mul_nonneg (inv_nonneg.mpr hp2pos.le) hp.1
        exact linePolyR_one_complex_ne_zero_of_re_nonneg hkN hA hζre
    have hnbhd : ∀ p ∈ K, ∃ (U : Set (ℂ × ℝ)) (δ : ℝ),
        IsOpen U ∧ p ∈ U ∧ 0 < δ ∧ ∀ q ∈ U, ∀ u ∈ Metric.ball (0 : ℂ) δ, 0 < G (q, u) := by
      intro p hp
      have hev : ∀ᶠ x in 𝓝 (p, (0 : ℂ)), 0 < G x :=
        hG_cont.continuousAt.eventually (Ioi_mem_nhds (hG_pos p hp))
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
      rcases hev with ⟨P, hP, Q', hQ', hPQ⟩
      rcases mem_nhds_iff.mp hP with ⟨U, hUP, hUo, hpU⟩
      rcases Metric.mem_nhds_iff.mp hQ' with ⟨δ, hδ, hball⟩
      exact ⟨U, δ, hUo, hpU, hδ, fun q hq u hu ↦ hPQ (hUP hq) (hball hu)⟩
    choose U δ hUo hpU hδ hGU using hnbhd
    let U' : ℂ × ℝ → Set (ℂ × ℝ) := fun p ↦ if hp : p ∈ K then U p hp else ∅
    have hU'o : ∀ p ∈ K, IsOpen (U' p) := fun p hp ↦ by
      simp only [U', hp, dite_true]; exact hUo p hp
    have hU'cov : K ⊆ ⋃ p ∈ K, U' p := fun p hp ↦
      Set.mem_biUnion hp (by simp only [U', hp, dite_true]; exact hpU p hp)
    rcases hK_comp.elim_finite_subcover_image hU'o hU'cov with ⟨s_set, hs_set, hs_fin, hcover⟩
    let s : Finset (ℂ × ℝ) := hs_fin.toFinset
    have hsK : ∀ p ∈ s, p ∈ K := fun p hp ↦ hs_set (hs_fin.mem_toFinset.mp hp)
    have hs_ne : s.Nonempty := by
      rcases s.eq_empty_or_nonempty with hempty | hne
      · exfalso
        have hmem : ((0 : ℂ), (1 : ℝ)) ∈ K := by simp [K]
        have hcov := hcover hmem
        rw [Set.mem_iUnion₂] at hcov
        rcases hcov with ⟨p₀, hp₀s, _⟩
        have hp₀fin : p₀ ∈ s := hs_fin.mem_toFinset.mpr hp₀s
        rw [hempty] at hp₀fin
        exact Finset.notMem_empty _ hp₀fin
      · exact hne
    set δ₀ : ℝ := s.inf' hs_ne fun p ↦ if hp : p ∈ K then δ p hp else 1
    have hδ₀_pos : 0 < δ₀ := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      simp only [hsK p hp, dite_true]
      exact hδ p (hsK p hp)
    have hG_unif : ∀ p ∈ K, ∀ u : ℂ, ‖u‖ < δ₀ → 0 < G (p, u) := by
      intro p hp u hu
      have hmem := hcover hp
      rw [Set.mem_iUnion₂] at hmem
      rcases hmem with ⟨p₀, hp₀s, hpU₀⟩
      have hp₀fin : p₀ ∈ s := hs_fin.mem_toFinset.mpr hp₀s
      simp only [U', hs_set hp₀s, dite_true] at hpU₀
      have hle : δ₀ ≤ δ p₀ (hs_set hp₀s) := by
        have h1 := Finset.inf'_le (f := fun p ↦ if hp : p ∈ K then δ p hp else 1) hp₀fin
        simpa [hs_set hp₀s] using h1
      exact hGU p₀ (hs_set hp₀s) p hpU₀ u (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    refine ⟨δ₀⁻¹ + 1, by positivity, fun t ht w hw ↦ ?_⟩
    have ht_pos : 0 < t := by linarith [inv_pos.mpr hδ₀_pos]
    have hIt_ne : Complex.I * (t : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne')
    set ζ : ℂ := (Complex.I * (t : ℂ))⁻¹ * w
    have hζ_re : 0 ≤ ζ.re := by
      have hIinv : (Complex.I * (t : ℂ))⁻¹ = -(Complex.I * ((t⁻¹ : ℝ) : ℂ)) := by
        rw [mul_inv, Complex.inv_I, neg_mul, Complex.ofReal_inv, mul_comm]
      have hζeq : ζ = -((t⁻¹ : ℝ) : ℂ) * (Complex.I * w) := by
        rw [show ζ = (Complex.I * (t : ℂ))⁻¹ * w from rfl, hIinv]; ring
      rw [hζeq]
      simp only [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.I_mul_re, mul_neg, neg_neg]
      exact mul_nonneg (inv_nonneg.mpr ht_pos.le) hw
    set s_sc : ℝ := (1 + ‖ζ‖)⁻¹
    have hs_pos : 0 < s_sc := inv_pos.mpr (by linarith [norm_nonneg ζ])
    have hs_le1 : s_sc ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg ζ])
    set z₁ : ℂ := (s_sc : ℂ) * ζ
    have hz_mem : (z₁, s_sc) ∈ K := by
      refine ⟨?_, hs_pos.le, ?_⟩
      · rw [Complex.re_ofReal_mul]; exact mul_nonneg hs_pos.le hζ_re
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
        have hpos : (0 : ℝ) < 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
        dsimp only [s_sc]
        field_simp [hpos.ne']
        ring
    set u : ℂ := (s_sc : ℂ) * (Complex.I * (t : ℂ))⁻¹
    have hu_norm : ‖u‖ < δ₀ := by
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs_pos,
        abs_of_pos ht_pos]
      have h1 : s_sc * t⁻¹ ≤ t⁻¹ := mul_le_of_le_one_left (inv_nonneg.mpr ht_pos.le) hs_le1
      have h2 : t⁻¹ < δ₀ := by
        rw [inv_lt_comm₀ ht_pos hδ₀_pos]
        linarith
      linarith
    have hGpos := hG_unif (z₁, s_sc) hz_mem u hu_norm
    simp only [G, norm_pos_iff] at hGpos
    have hscale_ne : Complex.I * (t : ℂ) * (s_sc : ℂ)⁻¹ ≠ 0 :=
      mul_ne_zero hIt_ne (inv_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne'))
    have hmat_eq : w • A_C + B_C + (Complex.I * (t : ℂ)) • 1 =
        (Complex.I * (t : ℂ) * (s_sc : ℂ)⁻¹) • (z₁ • A_C + (s_sc : ℂ) • 1 + u • B_C) := by
      have hsC : (s_sc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      have h1 : Complex.I * (t : ℂ) * (s_sc : ℂ)⁻¹ * z₁ = w := by
        dsimp only [z₁, ζ]
        field_simp [hsC, htC, Complex.I_ne_zero]
      have h2 : Complex.I * (t : ℂ) * (s_sc : ℂ)⁻¹ * (s_sc : ℂ) = Complex.I * (t : ℂ) := by
        field_simp [hsC]
      have h3 : Complex.I * (t : ℂ) * (s_sc : ℂ)⁻¹ * u = 1 := by
        dsimp only [u]
        field_simp [hsC, htC, Complex.I_ne_zero]
      rw [h1, h2, h3, one_smul]
      abel
    rw [hQ_eval, hmat_eq, elemSymmMatrixR_smul]
    exact mul_ne_zero (pow_ne_zero k hscale_ne) hGpos
  rcases hlarge_T with ⟨T, hT_pos, hT_no⟩
  -- Step 3: Uniform bound on roots of Q t for t ∈ [0, T].
  have hroot_bdd : ∃ R : ℝ, 0 < R ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ w : ℂ, (Q t).eval w = 0 → ‖w‖ ≤ R := by
    have hev2 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
        elemSymmMatrixR k (A_C + p.1 • B_C + p.2 • (Complex.I • 1)) ≠ 0 := by
      have hcont' : Continuous fun p : ℂ × ℂ ↦
          elemSymmMatrixR k (A_C + p.1 • B_C + p.2 • (Complex.I • 1)) := by
        refine (continuous_elemSymmMatrixR_complex k).comp ?_
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact (continuous_const.add (continuous_fst.mul continuous_const)).add
          (continuous_snd.mul continuous_const)
      have h0 : elemSymmMatrixR k (A_C + (0 : ℂ) • B_C + (0 : ℂ) • (Complex.I • 1)) ≠ 0 := by
        simpa using hSA_C_ne
      exact hcont'.continuousAt.eventually (isOpen_ne.mem_nhds h0)
    rcases Metric.mem_nhds_iff.mp hev2 with ⟨δ, hδ, hball⟩
    set R : ℝ := (max 1 T + 1) / δ
    refine ⟨R, by positivity, fun t ht w hw ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hw_pos : 0 < ‖w‖ := lt_trans (by positivity) hgt
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    have hmem : (w⁻¹, w⁻¹ * (t : ℂ)) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, norm_inv, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      refine max_lt ?_ ?_
      · have h1 : (1 : ℝ) / R < δ := by
          have : (1 : ℝ) < max 1 T + 1 := by linarith [le_max_left (1 : ℝ) T]
          rw [div_lt_iff₀ (by positivity)]
          dsimp only [R]; field_simp [hδ.ne']; linarith
        have h2 : ‖w‖⁻¹ < R⁻¹ := inv_strictAnti₀ (by positivity) hgt
        rw [one_div] at h1; linarith
      · have h1 : T / R < δ := by
          have : T < max 1 T + 1 := by linarith [le_max_right (1 : ℝ) T]
          rw [div_lt_iff₀ (by positivity)]
          dsimp only [R]; field_simp [hδ.ne']; linarith
        have h2 : ‖w‖⁻¹ * t ≤ R⁻¹ * T :=
          mul_le_mul (inv_anti₀ (by positivity) hgt.le) ht.2 ht.1 (inv_nonneg.mpr (by positivity))
        rw [div_eq_mul_inv, mul_comm] at h1; linarith
    have hne := hball hmem
    have hmat : w • A_C + B_C + (Complex.I * (t : ℂ)) • 1 =
        w • (A_C + w⁻¹ • B_C + (w⁻¹ * (t : ℂ)) • (Complex.I • 1)) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hw_ne, one_smul]
      have : w * (w⁻¹ * (t : ℂ)) * Complex.I = Complex.I * (t : ℂ) := by
        rw [← mul_assoc, mul_inv_cancel₀ hw_ne, one_mul, mul_comm]
      rw [this]
    rw [hQ_eval, hmat, elemSymmMatrixR_smul] at hw
    exact mul_ne_zero (pow_ne_zero k hw_ne) hne hw
  rcases hroot_bdd with ⟨R, hR_pos, hR_bdd⟩
  -- Step 4: Perturbation lemma for Q t.
  have hopen_root : ∀ {t₁ : ℝ} {w₁ : ℂ}, 0 < w₁.im → (Q t₁).eval w₁ = 0 →
      ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, |t - t₁| < η → ∃ α : ℂ, 0 < α.im ∧ (Q t).eval α = 0 := by
    intro t₁ w₁ hw₁ hQ1
    have hcont1 : Continuous fun t : ℝ ↦ ‖(Q t).eval w₁‖ :=
      continuous_norm.comp (hQ_cont.comp (continuous_id.prodMk continuous_const))
    have hbound_pos : 0 < elemSymmMatrix k A * (w₁.im / 2) ^ k :=
      mul_pos hSA_pos (pow_pos (half_pos hw₁) k)
    have hev : ∀ᶠ t in 𝓝 t₁, ‖(Q t).eval w₁‖ < elemSymmMatrix k A * (w₁.im / 2) ^ k :=
      (hcont1.continuousAt (x := t₁)).eventually (by
        dsimp only
        rw [hQ1, norm_zero]
        exact Iio_mem_nhds hbound_pos)
    rcases Metric.mem_nhds_iff.mp hev with ⟨η, hη, hball⟩
    refine ⟨η, hη, fun t ht ↦ ?_⟩
    have hsmall : ‖(Q t).eval w₁‖ < elemSymmMatrix k A * (w₁.im / 2) ^ k :=
      hball (by rwa [Metric.mem_ball, Real.dist_eq])
    exact exists_root_upper_half_near hSA_pos (hQ_deg t) (hQ_lead t) hw₁ hsmall
  -- Step 5: Main contradiction via sSup on [0, T].
  refine splits_of_complex_roots_real hp0 fun w₀ hw₀ ↦ ?_
  by_contra hw₀_im
  have hQ0_eq : (linePolyR k A B).map (algebraMap ℝ ℂ) = Q 0 := by
    simp [Q, map_linePolyR, A_C, B_C]
  have hw₀_upper : ∃ w : ℂ, 0 < w.im ∧ (Q 0).eval w = 0 := by
    rcases lt_or_gt_of_ne hw₀_im with hlt | hgt
    · refine ⟨starRingEnd ℂ w₀, by simp [hlt], ?_⟩
      rw [← hQ0_eq, eval_star_real_poly, hw₀, map_zero]
    · exact ⟨w₀, hgt, by rwa [← hQ0_eq]⟩
  let E : Set ℝ := {t ∈ Set.Icc 0 T | ∃ w : ℂ, 0 < w.im ∧ (Q t).eval w = 0}
  have h0E : 0 ∈ E := ⟨⟨le_rfl, hT_pos.le⟩, hw₀_upper⟩
  have hE_bdd : BddAbove E := ⟨T, fun _ ht ↦ ht.1.2⟩
  set tstar : ℝ := sSup E
  have htstar_Icc : tstar ∈ Set.Icc 0 T :=
    ⟨le_csSup hE_bdd h0E, csSup_le ⟨0, h0E⟩ fun _ ht ↦ ht.1.2⟩
  have hseq : ∀ n : ℕ, ∃ t ∈ E, tstar - 1 / ((n : ℝ) + 1) < t := fun n ↦
    exists_lt_of_lt_csSup ⟨0, h0E⟩
      (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  choose tSeq htSeqE htSeq_gt using hseq
  choose wSeq hwSeq_im hwSeq_root using fun n ↦ (htSeqE n).2
  have htSeq_tend : Tendsto tSeq atTop (𝓝 tstar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ tstar - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ tstar) ?_ tendsto_const_nhds
      (fun n ↦ (htSeq_gt n).le) (fun n ↦ le_csSup hE_bdd (htSeqE n))
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [sub_zero] using tendsto_const_nhds.sub h0
  have hwSeq_mem : ∀ n, wSeq n ∈ Metric.closedBall (0 : ℂ) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR_bdd (tSeq n) (htSeqE n).1 (wSeq n) (hwSeq_root n)
  obtain ⟨wstar, _, φ, hφ_mono, hw_tend⟩ :=
    (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hwSeq_mem
  have hwstar_im_nn : 0 ≤ wstar.im :=
    ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hw_tend)
      (Eventually.of_forall fun n ↦ (hwSeq_im (φ n)).le)
  have hQstar : (Q tstar).eval wstar = 0 := by
    have hpair : Tendsto (fun n ↦ (tSeq (φ n), wSeq (φ n))) atTop (𝓝 (tstar, wstar)) :=
      (htSeq_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds hw_tend
    have hlim : Tendsto (fun n ↦ (Q (tSeq (φ n))).eval (wSeq (φ n))) atTop
        (𝓝 ((Q tstar).eval wstar)) :=
      hQ_cont.continuousAt.tendsto.comp hpair
    have hconst : (fun n ↦ (Q (tSeq (φ n))).eval (wSeq (φ n))) = fun _ ↦ (0 : ℂ) :=
      funext fun n ↦ hwSeq_root (φ n)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have htstar_lt_T : tstar < T := by
    rcases eq_or_lt_of_le htstar_Icc.2 with hEq | hLt
    · exfalso
      exact hT_no T le_rfl wstar hwstar_im_nn (hEq ▸ hQstar)
    · exact hLt
  have htstar_pos : 0 < tstar := by
    rcases hw₀_upper with ⟨w₁, hw₁_im, hw₁_root⟩
    rcases hopen_root hw₁_im hw₁_root with ⟨η, hη, hnear⟩
    set t₁ : ℝ := min (η / 2) T
    have ht₁_pos : 0 < t₁ := lt_min (half_pos hη) hT_pos
    have ht₁_mem : t₁ ∈ E := ⟨⟨ht₁_pos.le, min_le_right _ _⟩,
      hnear t₁ (by rw [sub_zero, abs_of_pos ht₁_pos]; linarith [min_le_left (η / 2) T])⟩
    exact lt_of_lt_of_le ht₁_pos (le_csSup hE_bdd ht₁_mem)
  have hwstar_im_pos : 0 < wstar.im := by
    rcases eq_or_lt_of_le hwstar_im_nn with h0 | hpos
    · exfalso
      have hwreal : wstar = (wstar.re : ℂ) := Complex.ext rfl (by simp [← h0])
      exact hno_real htstar_pos wstar.re (hwreal ▸ hQstar)
    · exact hpos
  rcases hopen_root hwstar_im_pos hQstar with ⟨η, hη, hnear⟩
  set t' : ℝ := min (tstar + η / 2) T
  have ht'_gt : tstar < t' := lt_min (by linarith) htstar_lt_T
  have ht'_mem : t' ∈ E := ⟨⟨by linarith [htstar_Icc.1], min_le_right _ _⟩,
    hnear t' (by
      rw [abs_of_pos (sub_pos.mpr ht'_gt)]
      linarith [min_le_left (tstar + η / 2) T])⟩
  exact not_lt_of_ge (le_csSup hE_bdd ht'_mem) ht'_gt

end GardingHyperbolicity

end TauCeti.PDE
