module

public import PaperLib.Optimization.SumOfSquares.BiquadraticSOS

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Hilbert's 1888 Theorem on Nonnegative Ternary Quartics and Bivariate Degree-4 Polynomials

This module proves **Hilbert's 1888 Theorem** for nonnegative real ternary quartics and bivariate
degree-4 polynomials via an elementary, self-contained descent in Lean with standard axioms,
building on `PaperLib.Optimization.SumOfSquares.BiquadraticSOS`:

1. **Ternary quartics with two independent real zeros**: moving two linearly independent zeros to
   `(0, 1, 0)` and `(0, 0, 1)` reduces a nonnegative homogeneous ternary quartic to a biquadratic
   `(2, 2)` polynomial in `(y, z)`, whose bilinear SOS representation
   (`isBilinearSOS_of_eval_nonneg`) homogenizes directly to a sum of squares of quadratic forms
   (`IsBoundedDegreeSOS 2`).
2. **Ternary quartics with one nonzero real zero**: moving the zero to `(0, 0, 1)` writes
   `g(x, y, z) = c₂(x, y) z^2 + c₃(x, y) z + c₄(x, y)` and splits by the rank of the nonnegative
   binary quadratic form `c₂`:
   - `c₂ = 0`: reduces directly to a nonnegative binary quartic `c₄`;
   - `rank(c₂) = 1`: linear change makes `c₂ = x^2`, `x ∣ c₃`, completing the square leaves a
     nonnegative binary quartic;
   - `rank(c₂) = 2`: linear change makes `c₂ = x^2 + y^2`, and subtracting the minimum
     `λ = min_{x^2 + y^2 = 1} (c₄(x, y) - c₃(x, y)^2 / 4)` times `(x^2 + y^2)^2` produces a second
     linearly independent real zero.
3. **Hilbert's 1888 theorem for ternary quartics and bivariate quartics**:
   - `isBoundedDegreeSOS_two_of_isHomogeneous_four_fin_three` and
     `isSumSq_of_isHomogeneous_four_fin_three`: every nonnegative homogeneous ternary quartic
     `f : MvPolynomial (Fin 3) ℝ` satisfies `IsBoundedDegreeSOS 2 f` (and `IsSumSq f`).
   - `isBoundedDegreeSOS_two_of_totalDegree_le_four_fin_two` and
     `isSumSq_of_totalDegree_le_four_fin_two`: every nonnegative bivariate polynomial
     `p : MvPolynomial (Fin 2) ℝ` with `p.totalDegree ≤ 4` satisfies `IsBoundedDegreeSOS 2 p` (and
     `IsSumSq p`), obtained by degree-4 homogenization, continuity at the line at infinity, and
     specialization `X 2 = 1`.

## Main declarations

- `Optimization.SumOfSquares.isBoundedDegreeSOS_two_of_isHomogeneous_four_fin_three`,
  `Optimization.SumOfSquares.isSumSq_of_isHomogeneous_four_fin_three`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_two_of_totalDegree_le_four_fin_two`,
  `Optimization.SumOfSquares.isSumSq_of_totalDegree_le_four_fin_two`.
-/

public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Linear substitutions and ternary quartics with two independent zeros -/

section TernaryQuarticTwoZeros

private noncomputable def linSubst {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval fun i ↦ ∑ j : Fin n, C (M i j) * X j

private lemma eval_linSubst {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (linSubst M f) = eval (M.mulVec x) f := by
  have hcomp : (aeval x).comp (linSubst M) = aeval (M.mulVec x) :=
    algHom_ext fun i ↦ by simp [linSubst, Matrix.mulVec, dotProduct]
  have hf := AlgHom.congr_fun hcomp f
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using hf

private lemma isHomogeneous_linSubst {n d : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous d) :
    (linSubst M f).IsHomogeneous d := by
  rw [f.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hs_deg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hs)
  rw [linSubst, aeval_monomial, algebraMap_eq]
  refine IsHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  have hpow : ∀ i ∈ s.support,
      ((∑ j : Fin n, C (M i j) * (X j : MvPolynomial (Fin n) ℝ)) ^ s i).IsHomogeneous (s i) :=
    fun i _ ↦ by
      simpa using (IsHomogeneous.sum _ _ 1 fun j _ ↦ isHomogeneous_C_mul_X _ _).pow (s i)
  have hprod := IsHomogeneous.prod s.support
    (fun i ↦ (∑ j : Fin n, C (M i j) * X j) ^ s i) (fun i ↦ s i) hpow
  rwa [show ∑ i ∈ s.support, s i = d from hs_deg] at hprod

private lemma totalDegree_finsetProd {σ ι : Type*} (s : Finset ι) (g : ι → MvPolynomial σ ℝ) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma isBoundedDegreeSOS_linSubst {n d : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {f : MvPolynomial (Fin n) ℝ} (hf : IsBoundedDegreeSOS d f) :
    IsBoundedDegreeSOS d (linSubst M f) := by
  obtain ⟨k, h, hdeg, rfl⟩ := hf
  refine ⟨k, fun j ↦ linSubst M (h j), fun j ↦ ?_, by simp [map_sum, map_pow]⟩
  dsimp only
  rw [(h j).as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hs_le : s.degree ≤ d := (le_totalDegree hs).trans (hdeg j)
  rw [linSubst, aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support,
          ((∑ m : Fin n, C (M i m) * (X m : MvPolynomial (Fin n) ℝ)) ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (s i) ?_)
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ ↦ ?_)
        exact (totalDegree_mul _ _).trans (by simp)
    _ = s.degree := by simp [Finsupp.degree_apply]
    _ ≤ d := hs_le

private lemma linSubst_comp {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    linSubst N (linSubst M f) = linSubst (M * N) f := by
  have hcomp : (linSubst N).comp (linSubst M) = linSubst (M * N) :=
    algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, linSubst, aeval_X, map_sum, map_mul, aeval_C,
        Matrix.mul_apply]
      calc ∑ x : Fin n, C (M i x) * ∑ j : Fin n, C (N x j) * (X j : MvPolynomial (Fin n) ℝ)
          = ∑ x : Fin n, ∑ j : Fin n, C (M i x * N x j) * X j := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
        _ = ∑ j : Fin n, ∑ x : Fin n, C (M i x * N x j) * X j := Finset.sum_comm
        _ = ∑ j : Fin n, (∑ x : Fin n, C (M i x) * C (N x j)) * X j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ ↦ by rw [map_mul]
  exact AlgHom.congr_fun hcomp f

private lemma linSubst_one {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    linSubst (1 : Matrix (Fin n) (Fin n) ℝ) f = f := by
  have h1 : linSubst (1 : Matrix (Fin n) (Fin n) ℝ) = AlgHom.id ℝ _ :=
    algHom_ext fun i ↦ by simp [linSubst, Matrix.one_apply]
  exact AlgHom.congr_fun h1 f

private lemma isBoundedDegreeSOS_of_linSubst_inv {n d : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hMN : M * N = 1) {f : MvPolynomial (Fin n) ℝ} (hf : IsBoundedDegreeSOS d (linSubst M f)) :
    IsBoundedDegreeSOS d f := by
  have h := isBoundedDegreeSOS_linSubst N hf
  rwa [linSubst_comp, hMN, linSubst_one] at h

private lemma exists_invertible_matrix_fin_three_one {u : Fin 3 → ℝ} (hu : u ≠ 0) :
    ∃ M N : Matrix (Fin 3) (Fin 3) ℝ, M * N = 1 ∧ N * M = 1 ∧ M.mulVec ![0, 0, 1] = u := by
  have hex : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext fun i ↦ by fin_cases i <;> simp [h])
  rcases hex with hu0 | hu1 | hu2
  · let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, u 0], ![1, 0, u 1], ![0, 1, u 2]]
    let N : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![-u 1 / u 0, 1, 0], ![-u 2 / u 0, 0, 1], ![1 / u 0, 0, 0]]
    refine ⟨M, N, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hu0] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hu0] <;> ring
    · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, u 0], ![0, 0, u 1], ![0, 1, u 2]]
    let N : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, -u 0 / u 1, 0], ![0, -u 2 / u 1, 1], ![0, 1 / u 1, 0]]
    refine ⟨M, N, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hu1] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hu1] <;> ring
    · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, u 0], ![0, 1, u 1], ![0, 0, u 2]]
    let N : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 0, -u 0 / u 2], ![0, 1, -u 1 / u 2], ![0, 0, 1 / u 2]]
    refine ⟨M, N, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hu2] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hu2] <;> ring
    · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma exists_invertible_matrix_fin_three_two {v : Fin 3 → ℝ}
    (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    ∃ M N : Matrix (Fin 3) (Fin 3) ℝ,
      M * N = 1 ∧ N * M = 1 ∧ M.mulVec ![0, 0, 1] = ![0, 0, 1] ∧ M.mulVec ![0, 1, 0] = v := by
  rcases hv with hv0 | hv1
  · let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, v 0, 0], ![1, v 1, 0], ![0, v 2, 1]]
    let N : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![-v 1 / v 0, 1, 0], ![1 / v 0, 0, 0], ![-v 2 / v 0, 0, 1]]
    refine ⟨M, N, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hv0] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hv0] <;> ring
    · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, v 0, 0], ![0, v 1, 0], ![0, v 2, 1]]
    let N : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, -v 0 / v 1, 0], ![0, 1 / v 1, 0], ![0, -v 2 / v 1, 1]]
    refine ⟨M, N, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hv1] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hv1] <;> ring
    · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma eval_pderiv_eq_zero_of_nonneg_zero {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hnonneg : ∀ x : Fin n → ℝ, 0 ≤ eval x f) {z : Fin n → ℝ} (hz : eval z f = 0) (i : Fin n) :
    eval z (pderiv i f) = 0 := by
  classical
  let subst : MvPolynomial (Fin n) ℝ →ₐ[ℝ] Polynomial ℝ :=
    aeval fun j ↦ if j = i then Polynomial.X else Polynomial.C (z j)
  let P : Polynomial ℝ := subst f
  have hP_eval : ∀ t : ℝ, P.eval t = eval (Function.update z i t) f := fun t ↦ by
    have hcomp : (Polynomial.aeval t).comp subst = aeval (Function.update z i t) :=
      algHom_ext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [subst]
        · simp [subst, hj]
    have hf := AlgHom.congr_fun hcomp f
    have h1 : (Polynomial.aeval t) (subst f) = Polynomial.eval t (subst f) := rfl
    have h2 : aeval (Function.update z i t) f = eval (Function.update z i t) f := rfl
    rw [← h1, ← h2]
    exact hf
  have hP_deriv : ∀ q : MvPolynomial (Fin n) ℝ,
      (subst q).derivative = subst (pderiv i q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C a => simp [subst]
    | add p q hp hq => simp [hp, hq]
    | mul_X p j ih =>
      by_cases hj : j = i
      · subst hj
        simp only [pderiv_mul, pderiv_X_self, mul_one, map_add, map_mul, subst, aeval_X,
          ↓reduceIte, Polynomial.derivative_mul, Polynomial.derivative_X]
        rw [ih]
      · rw [pderiv_mul, pderiv_X_of_ne hj, mul_zero, add_zero, map_mul subst,
          map_mul subst, Polynomial.derivative_mul]
        have hXj : subst (X j) = Polynomial.C (z j) := by simp [subst, hj]
        rw [hXj, Polynomial.derivative_C, mul_zero, add_zero, ih]
  have hmin : IsLocalMin (fun t : ℝ ↦ P.eval t) (z i) := Filter.Eventually.of_forall fun t ↦ by
    change P.eval (z i) ≤ P.eval t
    rw [hP_eval t, hP_eval (z i), Function.update_eq_self, hz]
    exact hnonneg _
  have hd0 : deriv (fun t : ℝ ↦ P.eval t) (z i) = 0 := hmin.deriv_eq_zero
  rw [P.deriv] at hd0
  have hcomp_d : (Polynomial.aeval (z i)).comp subst = aeval z :=
    algHom_ext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [subst]
      · simp [subst, hj]
  have hev_d : P.derivative.eval (z i) = eval z (pderiv i f) := by
    rw [show P.derivative = subst (pderiv i f) from hP_deriv f]
    have hf := AlgHom.congr_fun hcomp_d (pderiv i f)
    have h1 : (Polynomial.aeval (z i)) (subst (pderiv i f)) =
        Polynomial.eval (z i) (subst (pderiv i f)) := rfl
    have h2 : aeval z (pderiv i f) = eval z (pderiv i f) := rfl
    rw [← h1, ← h2]
    exact hf
  linarith

private lemma coeff_eq_zero_of_deg_four_coord_gt_two {g : MvPolynomial (Fin 3) ℝ}
    (hg : g.IsHomogeneous 4) (hnonneg : ∀ x : Fin 3 → ℝ, 0 ≤ eval x g)
    {k : Fin 3} (hk0 : eval (Pi.single k 1) g = 0)
    {s : Fin 3 →₀ ℕ} (hsk : 2 < s k) : g.coeff s = 0 := by
  by_cases hs_deg : s.degree = 4
  · have hdeg_split : s 0 + s 1 + s 2 = 4 := by
      simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype, Fin.sum_univ_three] using hs_deg
    have hsk_le : s k ≤ 4 := by
      have h0 : s 0 ≤ 4 := by omega
      have h1 : s 1 ≤ 4 := by omega
      have h2 : s 2 ≤ 4 := by omega
      fin_cases k <;> assumption
    rcases (by omega : s k = 4 ∨ s k = 3) with h4 | h3
    · have hs_single : s = Finsupp.single k 4 := by
        ext j; fin_cases k <;> fin_cases j <;> simp at h4 ⊢ <;> omega
      rw [hs_single, hg.coeff_single_eq_eval k, hk0]
    · obtain ⟨j, hj_ne, hsj⟩ : ∃ j : Fin 3, j ≠ k ∧ s j = 1 := by
        fin_cases k
        · simp at h3
          rcases (by omega : s 1 = 1 ∨ s 2 = 1) with h | h
          · exact ⟨1, by decide, h⟩
          · exact ⟨2, by decide, h⟩
        · simp at h3
          rcases (by omega : s 0 = 1 ∨ s 2 = 1) with h | h
          · exact ⟨0, by decide, h⟩
          · exact ⟨2, by decide, h⟩
        · simp at h3
          rcases (by omega : s 0 = 1 ∨ s 1 = 1) with h | h
          · exact ⟨0, by decide, h⟩
          · exact ⟨1, by decide, h⟩
      have hs_eq : s = Finsupp.single k 3 + Finsupp.single j 1 := by
        ext m; fin_cases k <;> fin_cases j <;> fin_cases m <;> simp_all
      have hpd0 : eval (Pi.single k 1) (pderiv j g) = 0 :=
        eval_pderiv_eq_zero_of_nonneg_zero hnonneg hk0 j
      have hpd_hom : (pderiv j g).IsHomogeneous 3 := hg.pderiv
      have hc_pd := hpd_hom.coeff_single_eq_eval k
      rw [hpd0, coeff_pderiv, ← hs_eq, Finsupp.single_eq_of_ne hj_ne] at hc_pd
      simpa using hc_pd
  · exact hg.coeff_eq_zero hs_deg

private lemma isBoundedDegreeSOS_two_of_std_two_zeros {g : MvPolynomial (Fin 3) ℝ}
    (hg : g.IsHomogeneous 4) (hnonneg : ∀ x : Fin 3 → ℝ, 0 ≤ eval x g)
    (he₁ : eval ![0, 1, 0] g = 0) (he₂ : eval ![0, 0, 1] g = 0) :
    IsBoundedDegreeSOS 2 g := by
  have h1_single : (Pi.single (1 : Fin 3) 1 : Fin 3 → ℝ) = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp
  have h2_single : (Pi.single (2 : Fin 3) 1 : Fin 3 → ℝ) = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  have hc_gt1 : ∀ s : Fin 3 →₀ ℕ, 2 < s 1 → g.coeff s = 0 := fun s hs ↦
    coeff_eq_zero_of_deg_four_coord_gt_two hg hnonneg (by rwa [h1_single]) hs
  have hc_gt2 : ∀ s : Fin 3 →₀ ℕ, 2 < s 2 → g.coeff s = 0 := fun s hs ↦
    coeff_eq_zero_of_deg_four_coord_gt_two hg hnonneg (by rwa [h2_single]) hs
  let idx : ℕ → ℕ → Fin 3 →₀ ℕ := fun a b ↦
    Finsupp.single 0 (4 - a - b) + Finsupp.single 1 a + Finsupp.single 2 b
  have hidx_apply : ∀ a b : ℕ, a ≤ 2 → b ≤ 2 →
      idx a b 0 = 4 - a - b ∧ idx a b 1 = a ∧ idx a b 2 = b := fun a b _ _ ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp [idx]
  let coeffZ : ℕ → Polynomial ℝ := fun b ↦
    ∑ a ∈ Finset.range 3, Polynomial.C (g.coeff (idx a b)) * Polynomial.X ^ a
  let A : Polynomial ℝ := coeffZ 0
  let B : Polynomial ℝ := Polynomial.C (2⁻¹ : ℝ) * coeffZ 1
  let C_poly : Polynomial ℝ := coeffZ 2
  have hcoeffZ_deg : ∀ b : ℕ, (coeffZ b).natDegree ≤ 2 := fun b ↦ by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun a ha ↦ ?_⟩
    have ha2 : a ≤ 2 := by simp only [Finset.mem_range] at ha; omega
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_pow_le.trans (by simpa using ha2))
  have hA_deg : A.natDegree ≤ 2 := hcoeffZ_deg 0
  have hB_deg : B.natDegree ≤ 2 := (Polynomial.natDegree_C_mul_le _ _).trans (hcoeffZ_deg 1)
  have hC_deg : C_poly.natDegree ≤ 2 := hcoeffZ_deg 2
  have hidx_inj : ∀ a₁ b₁ a₂ b₂ : ℕ, a₁ ≤ 2 → b₁ ≤ 2 → a₂ ≤ 2 → b₂ ≤ 2 →
      idx a₁ b₁ = idx a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := fun a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h ↦ by
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h 2
    rw [(hidx_apply a₁ b₁ ha₁ hb₁).2.1, (hidx_apply a₂ b₂ ha₂ hb₂).2.1] at h1
    rw [(hidx_apply a₁ b₁ ha₁ hb₁).2.2, (hidx_apply a₂ b₂ ha₂ hb₂).2.2] at h2
    exact ⟨h1, h2⟩
  have hg_sum : g = ∑ b ∈ Finset.range 3, ∑ a ∈ Finset.range 3,
      C (g.coeff (idx a b)) * X 0 ^ (4 - a - b) * X 1 ^ a * X 2 ^ b := by
    let S : Finset (Fin 3 →₀ ℕ) :=
      (Finset.range 3 ×ˢ Finset.range 3).image fun p ↦ idx p.1 p.2
    have hsub : g.support ⊆ S := fun s hs ↦ by
      have hs_deg : s.degree = 4 := by
        rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.mp hs)
      have hdeg_split : s 0 + s 1 + s 2 = 4 := by
        simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype, Fin.sum_univ_three] using hs_deg
      have hs1_le : s 1 ≤ 2 := le_of_not_gt fun hgt ↦ mem_support_iff.mp hs (hc_gt1 s hgt)
      have hs2_le : s 2 ≤ 2 := le_of_not_gt fun hgt ↦ mem_support_iff.mp hs (hc_gt2 s hgt)
      refine Finset.mem_image.mpr ⟨(s 1, s 2), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · ext i
        fin_cases i
        · have h0 := (hidx_apply (s 1) (s 2) hs1_le hs2_le).1
          change idx (s 1) (s 2) 0 = s 0; omega
        · exact (hidx_apply (s 1) (s 2) hs1_le hs2_le).2.1
        · exact (hidx_apply (s 1) (s 2) hs1_le hs2_le).2.2
    have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ idx p.1 p.2)
        (Finset.range 3 ×ˢ Finset.range 3 : Finset (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp₁ hp₂
      obtain ⟨ha, hb⟩ := hidx_inj p₁.1 p₁.2 p₂.1 p₂.2
        (by omega) (by omega) (by omega) (by omega) heq
      exact Prod.ext ha hb
    conv_lhs => rw [g.as_sum]
    rw [Finset.sum_subset hsub (fun s _ hs ↦ by rw [notMem_support_iff.mp hs, monomial_zero]),
      Finset.sum_image hinj, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun a ha ↦ ?_
    have ha2 : a ≤ 2 := by simp only [Finset.mem_range] at ha; omega
    have hb2 : b ≤ 2 := by simp only [Finset.mem_range] at hb; omega
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    rw [(hidx_apply a b ha2 hb2).1, (hidx_apply a b ha2 hb2).2.1, (hidx_apply a b ha2 hb2).2.2]
    ring
  have hg_eval_one : ∀ y z : ℝ,
      eval ![1, y, z] g = A.eval y + 2 * B.eval y * z + C_poly.eval y * z ^ 2 := fun y z ↦ by
    have hx0 : eval ![1, y, z] (X 0) = 1 := by simp
    have hx1 : eval ![1, y, z] (X 1) = y := by simp
    have hx2 : eval ![1, y, z] (X 2) = z := by simp
    have hsum_eval : eval ![1, y, z] g = ∑ b ∈ Finset.range 3, ∑ a ∈ Finset.range 3,
        g.coeff (idx a b) * 1 ^ (4 - a - b) * y ^ a * z ^ b := by
      conv_lhs => rw [hg_sum]
      simp only [map_sum, map_mul, map_pow, eval_C, hx0, hx1, hx2]
    rw [hsum_eval]
    simp only [A, B, C_poly, coeffZ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, one_pow, mul_one]
    ring
  obtain ⟨k, u, v, hu_deg, hv_deg, hsum⟩ :=
    isBilinearSOS_of_eval_nonneg hA_deg hB_deg hC_deg
      (fun y z ↦ hg_eval_one y z ▸ hnonneg ![1, y, z])
  let H : Fin k → MvPolynomial (Fin 3) ℝ := fun j ↦
    C ((u j).coeff 0) * X 0 ^ 2 + C ((u j).coeff 1) * X 0 * X 1 +
      C ((v j).coeff 0) * X 0 * X 2 + C ((v j).coeff 1) * X 1 * X 2
  have hH_hom : ∀ j : Fin k, (H j).IsHomogeneous 2 := fun j ↦ by
    dsimp [H]
    have h00 : (C ((u j).coeff 0) * (X 0 : MvPolynomial (Fin 3) ℝ) ^ 2).IsHomogeneous 2 :=
      ((isHomogeneous_X ℝ (0 : Fin 3)).pow 2).C_mul _
    have h01 : (C ((u j).coeff 1) * (X 0 : MvPolynomial (Fin 3) ℝ) * X 1).IsHomogeneous 2 := by
      rw [mul_assoc]; exact ((isHomogeneous_X ℝ (0 : Fin 3)).mul (isHomogeneous_X ℝ 1)).C_mul _
    have h02 : (C ((v j).coeff 0) * (X 0 : MvPolynomial (Fin 3) ℝ) * X 2).IsHomogeneous 2 := by
      rw [mul_assoc]; exact ((isHomogeneous_X ℝ (0 : Fin 3)).mul (isHomogeneous_X ℝ 2)).C_mul _
    have h12 : (C ((v j).coeff 1) * (X 1 : MvPolynomial (Fin 3) ℝ) * X 2).IsHomogeneous 2 := by
      rw [mul_assoc]; exact ((isHomogeneous_X ℝ (1 : Fin 3)).mul (isHomogeneous_X ℝ 2)).C_mul _
    exact ((h00.add h01).add h02).add h12
  have hH_deg : ∀ j : Fin k, (H j).totalDegree ≤ 2 := fun j ↦ by
    by_cases hj0 : H j = 0
    · simp [hj0]
    · rw [(hH_hom j).totalDegree hj0]
  have h_lin_eq : ∀ P : Polynomial ℝ, P.natDegree ≤ 1 → ∀ y : ℝ,
      P.eval y = P.coeff 0 + P.coeff 1 * y := fun P hP y ↦ by
    have hP_eq : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X := by
      ext m
      rcases m with _ | _ | m
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree < m + 2 by omega)]; simp
    conv_lhs => rw [hP_eq]; simp
  have hH_eval_one : ∀ (j : Fin k) (y z : ℝ),
      eval ![1, y, z] (H j) = (u j).eval y + (v j).eval y * z := fun j y z ↦ by
    have hx0 : eval ![1, y, z] (X 0) = 1 := by simp
    have hx1 : eval ![1, y, z] (X 1) = y := by simp
    have hx2 : eval ![1, y, z] (X 2) = z := by simp
    rw [h_lin_eq (u j) (hu_deg j) y, h_lin_eq (v j) (hv_deg j) y]
    simp only [H, map_add, map_mul, map_pow, eval_C, hx0, hx1, hx2]
    ring
  refine ⟨k, H, hH_deg, ?_⟩
  have hsum_hom : (∑ j : Fin k, H j ^ 2).IsHomogeneous 4 :=
    IsHomogeneous.sum _ _ 4 fun j _ ↦ by simpa using (hH_hom j).pow 2
  refine TauCeti.dehomogenize_injOn 0 4 hg hsum_hom ?_
  refine MvPolynomial.funext fun w ↦ ?_
  rw [TauCeti.eval_dehomogenize, TauCeti.eval_dehomogenize]
  have hins : Fin.insertNth (0 : Fin 3) 1 w = ![1, w 0, w 1] := by ext i; fin_cases i <;> rfl
  rw [hins, hg_eval_one, hsum]
  simp only [map_sum, map_pow, hH_eval_one]

private lemma isBoundedDegreeSOS_two_of_two_zeros {g : MvPolynomial (Fin 3) ℝ}
    (hg : g.IsHomogeneous 4) (hnonneg : ∀ x : Fin 3 → ℝ, 0 ≤ eval x g)
    {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hindep : ∀ c : ℝ, v ≠ c • u)
    (hu0 : eval u g = 0) (hv0 : eval v g = 0) :
    IsBoundedDegreeSOS 2 g := by
  obtain ⟨M₁, N₁, hMN₁, -, hMu⟩ := exists_invertible_matrix_fin_three_one hu
  let g₁ := linSubst M₁ g
  have hg₁_hom : g₁.IsHomogeneous 4 := isHomogeneous_linSubst M₁ hg
  have hg₁_nn : ∀ x : Fin 3 → ℝ, 0 ≤ eval x g₁ := fun x ↦ by
    rw [eval_linSubst]; exact hnonneg _
  have hg₁_e₂ : eval ![0, 0, 1] g₁ = 0 := by rw [eval_linSubst, hMu, hu0]
  let v₁ : Fin 3 → ℝ := N₁.mulVec v
  have hv₁_map : M₁.mulVec v₁ = v := by
    dsimp [v₁]; rw [Matrix.mulVec_mulVec, hMN₁, Matrix.one_mulVec]
  have hg₁_v₁ : eval v₁ g₁ = 0 := by rw [eval_linSubst, hv₁_map, hv0]
  have hv₁_nz : v₁ 0 ≠ 0 ∨ v₁ 1 ≠ 0 := by
    by_contra h0
    push Not at h0
    have hv₁_eq : v₁ = v₁ 2 • ![0, 0, 1] := by ext i; fin_cases i <;> simp [h0]
    apply hindep (v₁ 2)
    calc v = M₁.mulVec v₁ := hv₁_map.symm
      _ = M₁.mulVec (v₁ 2 • ![0, 0, 1]) := by rw [← hv₁_eq]
      _ = v₁ 2 • (M₁.mulVec ![0, 0, 1]) := Matrix.mulVec_smul M₁ (v₁ 2) ![0, 0, 1]
      _ = v₁ 2 • u := by rw [hMu]
  obtain ⟨M₂, N₂, hMN₂, -, hM₂e₂, hM₂e₁⟩ := exists_invertible_matrix_fin_three_two hv₁_nz
  let g₂ := linSubst M₂ g₁
  have hg₂_sos : IsBoundedDegreeSOS 2 g₂ :=
    isBoundedDegreeSOS_two_of_std_two_zeros (isHomogeneous_linSubst M₂ hg₁_hom)
      (fun x ↦ by rw [eval_linSubst]; exact hg₁_nn _)
      (by rw [eval_linSubst, hM₂e₁, hg₁_v₁])
      (by rw [eval_linSubst, hM₂e₂, hg₁_e₂])
  exact isBoundedDegreeSOS_of_linSubst_inv hMN₁ (isBoundedDegreeSOS_of_linSubst_inv hMN₂ hg₂_sos)

end TernaryQuarticTwoZeros

/-! ### Binary quartics, one-zero ternary quartics, and Hilbert's 1888 theorem -/

section HilbertQuarticMain

private lemma isBoundedDegreeSOS_two_binary_quartic {q : MvPolynomial (Fin 2) ℝ}
    (hq : q.IsHomogeneous 4) (hnonneg : ∀ x : Fin 2 → ℝ, 0 ≤ eval x q) :
    IsBoundedDegreeSOS 2 q := by
  let P : Polynomial ℝ := aeval ![Polynomial.X, (1 : Polynomial ℝ)] q
  have hP_deg : P.natDegree ≤ 4 :=
    hq.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp
  have hP_eval : ∀ t : ℝ, P.eval t = eval ![t, 1] q := fun t ↦ by
    have hcomp : (Polynomial.aeval t).comp (aeval ![Polynomial.X, (1 : Polynomial ℝ)]) =
        aeval ![t, 1] := algHom_ext fun i ↦ by fin_cases i <;> simp
    have h := AlgHom.congr_fun hcomp q
    have h1 : (Polynomial.aeval t) P = P.eval t := rfl
    have h2 : aeval ![t, 1] q = eval ![t, 1] q := rfl
    rw [← h1, ← h2]
    exact h
  obtain ⟨u, v, hu_deg, hv_deg, hP_eq⟩ :=
    exists_uni_sq_add_sq_of_eval_nonneg (k := 2) hP_deg (fun t ↦ hP_eval t ▸ hnonneg ![t, 1])
  let hom2 : Polynomial ℝ → MvPolynomial (Fin 2) ℝ := fun r ↦
    C (r.coeff 2) * X 0 ^ 2 + C (r.coeff 1) * X 0 * X 1 + C (r.coeff 0) * X 1 ^ 2
  have hhom2_hom : ∀ r : Polynomial ℝ, (hom2 r).IsHomogeneous 2 := fun r ↦ by
    dsimp [hom2]
    have h2 : (C (r.coeff 2) * (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2).IsHomogeneous 2 :=
      ((isHomogeneous_X ℝ (0 : Fin 2)).pow 2).C_mul _
    have h1 : (C (r.coeff 1) * (X 0 : MvPolynomial (Fin 2) ℝ) * X 1).IsHomogeneous 2 := by
      rw [mul_assoc]; exact ((isHomogeneous_X ℝ (0 : Fin 2)).mul (isHomogeneous_X ℝ 1)).C_mul _
    have h0 : (C (r.coeff 0) * (X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).IsHomogeneous 2 :=
      ((isHomogeneous_X ℝ (1 : Fin 2)).pow 2).C_mul _
    exact (h2.add h1).add h0
  have hhom2_deg : ∀ r : Polynomial ℝ, (hom2 r).totalDegree ≤ 2 := fun r ↦ by
    by_cases hr0 : hom2 r = 0
    · simp [hr0]
    · rw [(hhom2_hom r).totalDegree hr0]
  have hhom2_eval : ∀ r : Polynomial ℝ, r.natDegree ≤ 2 → ∀ t : ℝ,
      eval ![t, 1] (hom2 r) = r.eval t := fun r hr t ↦ by
    have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X +
        Polynomial.C (r.coeff 2) * Polynomial.X ^ 2 := by
      ext m
      rcases m with _ | _ | _ | m
      · simp
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show r.natDegree < m + 3 by omega)]; simp
    have hx0 : eval ![t, 1] (X 0) = t := by simp
    have hx1 : eval ![t, 1] (X 1) = 1 := by simp
    conv_rhs => rw [hr_eq]
    simp only [hom2, map_add, map_mul, map_pow, eval_C, hx0, hx1, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    ring
  refine ⟨2, ![hom2 u, hom2 v], fun j ↦ by fin_cases j <;> exact hhom2_deg _, ?_⟩
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum_hom : (hom2 u ^ 2 + hom2 v ^ 2).IsHomogeneous 4 :=
    ((hhom2_hom u).pow 2).add ((hhom2_hom v).pow 2)
  refine TauCeti.dehomogenize_injOn 1 4 hq hsum_hom ?_
  refine MvPolynomial.funext fun w ↦ ?_
  rw [TauCeti.eval_dehomogenize, TauCeti.eval_dehomogenize]
  have hins : Fin.insertNth (1 : Fin 2) 1 w = ![w 0, 1] := by ext i; fin_cases i <;> rfl
  rw [hins, ← hP_eval (w 0), hP_eq, map_add, map_pow, map_pow,
    hhom2_eval u hu_deg (w 0), hhom2_eval v hv_deg (w 0)]
  simp

private noncomputable def liftXY : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  rename Fin.castSucc

private lemma eval_liftXY (q : MvPolynomial (Fin 2) ℝ) (x y z : ℝ) :
    eval ![x, y, z] (liftXY q) = eval ![x, y] q := by
  rw [liftXY, eval_rename]
  have hcomp : (![x, y, z] ∘ Fin.castSucc : Fin 2 → ℝ) = ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]

private lemma isHomogeneous_liftXY {d : ℕ} {q : MvPolynomial (Fin 2) ℝ} (hq : q.IsHomogeneous d) :
    (liftXY q).IsHomogeneous d := by
  rw [liftXY, q.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hs_deg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hq (mem_support_iff.mp hs)
  rw [rename_monomial]
  exact isHomogeneous_monomial _ (by simpa [Finsupp.degree_mapDomain] using hs_deg)

private lemma isBoundedDegreeSOS_liftXY {d : ℕ} {q : MvPolynomial (Fin 2) ℝ}
    (hq : IsBoundedDegreeSOS d q) : IsBoundedDegreeSOS d (liftXY q) := by
  obtain ⟨k, h, hdeg, rfl⟩ := hq
  refine ⟨k, fun j ↦ liftXY (h j), fun j ↦ (totalDegree_rename_le _ _).trans (hdeg j),
    by simp [map_sum, map_pow]⟩

private lemma decomp_std_one_zero {g : MvPolynomial (Fin 3) ℝ}
    (hg : g.IsHomogeneous 4) (hnonneg : ∀ x : Fin 3 → ℝ, 0 ≤ eval x g)
    (he₂ : eval ![0, 0, 1] g = 0) :
    ∃ c₂ c₃ c₄ : MvPolynomial (Fin 2) ℝ,
      c₂.IsHomogeneous 2 ∧ c₃.IsHomogeneous 3 ∧ c₄.IsHomogeneous 4 ∧
        g = liftXY c₂ * X 2 ^ 2 + liftXY c₃ * X 2 + liftXY c₄ := by
  have h2_single : (Pi.single (2 : Fin 3) 1 : Fin 3 → ℝ) = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  have hc_gt2 : ∀ s : Fin 3 →₀ ℕ, 2 < s 2 → g.coeff s = 0 := fun s hs ↦
    coeff_eq_zero_of_deg_four_coord_gt_two hg hnonneg (by rwa [h2_single]) hs
  let part : ℕ → MvPolynomial (Fin 2) ℝ := fun b ↦
    ∑ a ∈ Finset.range (5 - b),
      C (g.coeff (Finsupp.single 0 (4 - b - a) + Finsupp.single 1 a + Finsupp.single 2 b)) *
        X 0 ^ (4 - b - a) * X 1 ^ a
  have hpart_hom : ∀ b : ℕ, b ≤ 2 → (part b).IsHomogeneous (4 - b) := fun b hb ↦ by
    refine IsHomogeneous.sum _ _ _ fun a ha ↦ ?_
    have ha_le : a ≤ 4 - b := by simp only [Finset.mem_range] at ha; omega
    rw [mul_assoc]
    have hmul := ((isHomogeneous_X ℝ (0 : Fin 2)).pow (4 - b - a)).mul
      ((isHomogeneous_X ℝ (1 : Fin 2)).pow a)
    simpa [Nat.sub_add_cancel ha_le] using hmul.C_mul _
  refine ⟨part 2, part 1, part 0, hpart_hom 2 (by omega), hpart_hom 1 (by omega),
    hpart_hom 0 (by omega), ?_⟩
  let idx : ℕ → ℕ → Fin 3 →₀ ℕ := fun b a ↦
    Finsupp.single 0 (4 - b - a) + Finsupp.single 1 a + Finsupp.single 2 b
  have hidx_apply : ∀ b a : ℕ, idx b a 0 = 4 - b - a ∧ idx b a 1 = a ∧ idx b a 2 = b :=
    fun b a ↦ ⟨by simp [idx], by simp [idx], by simp [idx]⟩
  have hidx_inj : ∀ b₁ a₁ b₂ a₂ : ℕ, idx b₁ a₁ = idx b₂ a₂ → b₁ = b₂ ∧ a₁ = a₂ :=
    fun b₁ a₁ b₂ a₂ h ↦ by
      have h1 := DFunLike.congr_fun h 1
      have h2 := DFunLike.congr_fun h 2
      rw [(hidx_apply b₁ a₁).2.1, (hidx_apply b₂ a₂).2.1] at h1
      rw [(hidx_apply b₁ a₁).2.2, (hidx_apply b₂ a₂).2.2] at h2
      exact ⟨h2, h1⟩
  let S : Finset (Fin 3 →₀ ℕ) :=
    (Finset.range 3).biUnion fun b ↦ (Finset.range (5 - b)).image fun a ↦ idx b a
  have hsub : g.support ⊆ S := fun s hs ↦ by
    have hs_deg : s.degree = 4 := by
      rw [Finsupp.degree_eq_weight_one]; exact hg (mem_support_iff.mp hs)
    have hdeg_split : s 0 + s 1 + s 2 = 4 := by
      simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype, Fin.sum_univ_three] using hs_deg
    have hs2_le : s 2 ≤ 2 := le_of_not_gt fun hgt ↦ mem_support_iff.mp hs (hc_gt2 s hgt)
    refine Finset.mem_biUnion.mpr ⟨s 2, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨s 1, Finset.mem_range.mpr (by omega), ?_⟩⟩
    ext i
    fin_cases i
    · have h0 := (hidx_apply (s 2) (s 1)).1; change idx (s 2) (s 1) 0 = s 0; omega
    · exact (hidx_apply (s 2) (s 1)).2.1
    · exact (hidx_apply (s 2) (s 1)).2.2
  have hdisj : Set.PairwiseDisjoint (Finset.range 3 : Set ℕ)
      (fun b ↦ (Finset.range (5 - b)).image fun a ↦ idx b a) := by
    intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨a₂, -, heq⟩ := Finset.mem_image.mp hs₂
    exact hne (hidx_inj b₂ a₂ b₁ a₁ heq).1.symm
  have hsum_g : g = ∑ b ∈ Finset.range 3, ∑ a ∈ Finset.range (5 - b),
      C (g.coeff (idx b a)) * X 0 ^ (4 - b - a) * X 1 ^ a * X 2 ^ b := by
    conv_lhs => rw [g.as_sum]
    rw [Finset.sum_subset hsub (fun s _ hs ↦ by rw [notMem_support_iff.mp hs, monomial_zero]),
      Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ (hidx_inj b a₁ b a₂ h).2)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      (hidx_apply b a).1, (hidx_apply b a).2.1, (hidx_apply b a).2.2]
    ring
  rw [hsum_g, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hlift_part : ∀ b : ℕ, liftXY (part b) * X 2 ^ b =
      ∑ a ∈ Finset.range (5 - b),
        C (g.coeff (idx b a)) * X 0 ^ (4 - b - a) * X 1 ^ a * X 2 ^ b := fun b ↦ by
    simp only [part, liftXY, map_sum, map_mul, map_pow, rename_C, rename_X, Finset.sum_mul]
    rfl
  rw [← hlift_part 2, ← hlift_part 1, ← hlift_part 0, pow_one, pow_zero, mul_one]
  ring

private lemma binary_quad_coeffs (c₂ : MvPolynomial (Fin 2) ℝ) (hc₂ : c₂.IsHomogeneous 2) :
    ∃ a b c : ℝ, c₂ = C a * X 0 ^ 2 + C (2 * b) * X 0 * X 1 + C c * X 1 ^ 2 := by
  let a := c₂.coeff (Finsupp.single 0 2)
  let b := c₂.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) / 2
  let c := c₂.coeff (Finsupp.single 1 2)
  refine ⟨a, b, c, ?_⟩
  let S : Finset (Fin 2 →₀ ℕ) :=
    {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2}
  have hsub : c₂.support ⊆ S := fun s hs ↦ by
    have hs_deg : s.degree = 2 := by
      rw [Finsupp.degree_eq_weight_one]; exact hc₂ (mem_support_iff.mp hs)
    have hsplit : s 0 + s 1 = 2 := by
      simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype, Fin.sum_univ_two] using hs_deg
    have hcases : (s 0 = 2 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 1) ∨ (s 0 = 0 ∧ s 1 = 2) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [S, Finset.mem_insert, Finset.mem_singleton]
      left; ext i; fin_cases i <;> simp [h0, h1]
    · simp only [S, Finset.mem_insert, Finset.mem_singleton]
      right; left; ext i; fin_cases i <;> simp [h0, h1]
    · simp only [S, Finset.mem_insert, Finset.mem_singleton]
      right; right; ext i; fin_cases i <;> simp [h0, h1]
  have hne1 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  have hne2 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  have hne3 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 1 2 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  have hnot1 : Finsupp.single (0 : Fin 2) 2 ∉
      ({Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2} : Finset (Fin 2 →₀ ℕ)) := by
    simp [hne1, hne2]
  have hnot2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ∉
      ({Finsupp.single (1 : Fin 2) 2} : Finset (Fin 2 →₀ ℕ)) := by
    simp [hne3]
  conv_lhs => rw [c₂.as_sum]
  rw [Finset.sum_subset hsub (fun s _ hs ↦ by rw [notMem_support_iff.mp hs, monomial_zero])]
  change ∑ s ∈ insert (Finsupp.single 0 2)
      (insert (Finsupp.single 0 1 + Finsupp.single 1 1) {Finsupp.single 1 2}),
      monomial s (c₂.coeff s) = _
  rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
  simp only [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
    Finsupp.single_eq_same, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    pow_zero, pow_one, mul_one, one_mul, add_zero, zero_add]
  have hb2 : 2 * b = c₂.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) := by dsimp [b]; ring
  rw [hb2]
  dsimp [a, c]
  ring

private lemma quad_real_nonneg_props {a b c : ℝ}
    (h : ∀ z : ℝ, 0 ≤ a * z ^ 2 + b * z + c) :
    0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ 4 * a * c := by
  have hc : 0 ≤ c := by simpa using h 0
  have ha : 0 ≤ a := by
    by_contra hlt
    push Not at hlt
    let z : ℝ := max 1 ((|c| + |b| + 1) / (-a))
    have hz1 : 1 ≤ z := le_max_left _ _
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
    have hz_b : |c| + |b| + 1 ≤ z * (-a) := (div_le_iff₀ (by linarith)).mp (le_max_right _ _)
    have hmul : (|c| + |b| + 1) * z ≤ (-a) * z ^ 2 := by
      calc (|c| + |b| + 1) * z ≤ (z * (-a)) * z := mul_le_mul_of_nonneg_right hz_b hz_pos.le
        _ = (-a) * z ^ 2 := by ring
    have hc_le : c ≤ |c| * z :=
      (le_abs_self c).trans (by simpa using mul_le_mul_of_nonneg_left hz1 (abs_nonneg c))
    have hb_le : b * z ≤ |b| * z := mul_le_mul_of_nonneg_right (le_abs_self b) hz_pos.le
    nlinarith [h z]
  refine ⟨ha, hc, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb0 : b = 0 := by
      by_contra hne
      have hev := h (-(c + 1) / b)
      have hcalc : b * (-(c + 1) / b) = -(c + 1) := by field_simp [hne]
      nlinarith
    simp [hb0]
  · have hev := h (-b / (2 * a))
    have hmul := mul_nonneg (by linarith : 0 ≤ 4 * a) hev
    have hid : 4 * a * (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) = 4 * a * c - b ^ 2 := by
      field_simp [ha_pos.ne']; ring
    linarith

private lemma binary_quad_nonneg_props {a b c : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c := by
  have h1 := quad_real_nonneg_props (a := a) (b := 2 * b) (c := c)
    (fun z ↦ by simpa [mul_assoc] using h z 1)
  exact ⟨h1.1, h1.2.1, by linarith [h1.2.2]⟩

private lemma isBoundedDegreeSOS_two_of_std_one_zero_rank_one {g : MvPolynomial (Fin 3) ℝ}
    (hg : g.IsHomogeneous 4) (hnonneg : ∀ x : Fin 3 → ℝ, 0 ≤ eval x g)
    (he₂ : eval ![0, 0, 1] g = 0)
    {c₂ c₃ c₄ : MvPolynomial (Fin 2) ℝ}
    (hg_eq : g = liftXY c₂ * X 2 ^ 2 + liftXY c₃ * X 2 + liftXY c₄)
    {α β : ℝ} (hαβ_ne : α ≠ 0 ∨ β ≠ 0) (hc₂_sq : c₂ = (C α * X 0 + C β * X 1) ^ 2) :
    IsBoundedDegreeSOS 2 g := by
  obtain ⟨M, N, hMN, hMz, hM_lin, hM_z⟩ :
      ∃ M N : Matrix (Fin 3) (Fin 3) ℝ, M * N = 1 ∧
        M.mulVec ![0, 0, 1] = ![0, 0, 1] ∧
        (∀ x y z : ℝ, α * (M.mulVec ![x, y, z] 0) + β * (M.mulVec ![x, y, z] 1) = x) ∧
        (∀ x y z : ℝ, M.mulVec ![x, y, z] 2 = z) := by
    rcases hαβ_ne with hα | hβ
    · let M : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of ![![1 / α, -β / α, 0], ![0, 1, 0], ![0, 0, 1]]
      let N : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of ![![α, β, 0], ![0, 1, 0], ![0, 0, 1]]
      refine ⟨M, N, ?_, ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hα]; ring
      · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
        change α * (1 / α * x + -β / α * y + 0 * z) + β * (0 * x + 1 * y + 0 * z) = x
        field_simp [hα]; ring
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · let M : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of ![![0, 1, 0], ![1 / β, -α / β, 0], ![0, 0, 1]]
      let N : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of ![![α, β, 0], ![1, 0, 0], ![0, 0, 1]]
      refine ⟨M, N, ?_, ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hβ]; ring
      · ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
        change α * (0 * x + 1 * y + 0 * z) + β * (1 / β * x + -α / β * y + 0 * z) = x
        field_simp [hβ]; ring
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let g' := linSubst M g
  have hg'_hom : g'.IsHomogeneous 4 := isHomogeneous_linSubst M hg
  have hg'_nn : ∀ x : Fin 3 → ℝ, 0 ≤ eval x g' := fun x ↦ by
    rw [eval_linSubst]; exact hnonneg _
  have hg'_e₂ : eval ![0, 0, 1] g' = 0 := by rw [eval_linSubst, hMz, he₂]
  obtain ⟨d₂, d₃, d₄, -, hd₃_hom, hd₄_hom, hg'_eq⟩ :=
    decomp_std_one_zero hg'_hom hg'_nn hg'_e₂
  have hd₂_eq : d₂ = X 0 ^ 2 := by
    refine MvPolynomial.funext fun w ↦ ?_
    have hpoly_eq : ∀ z : ℝ,
        eval w d₂ * z ^ 2 + eval w d₃ * z + eval w d₄ =
          w 0 ^ 2 * z ^ 2 +
            eval ![M.mulVec ![w 0, w 1, 0] 0, M.mulVec ![w 0, w 1, 0] 1] c₃ * z +
            eval ![M.mulVec ![w 0, w 1, 0] 0, M.mulVec ![w 0, w 1, 0] 1] c₄ := fun z ↦ by
      have hw : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
      have hz : eval ![w 0, w 1, z] (X 2) = z := by simp
      have hM_xy : ∀ i : Fin 2, M.mulVec ![w 0, w 1, z] i.castSucc =
          M.mulVec ![w 0, w 1, 0] i.castSucc := fun i ↦ by
        have hsub : M.mulVec ![w 0, w 1, z] - M.mulVec ![w 0, w 1, 0] =
            z • M.mulVec ![0, 0, 1] := by
          rw [← Matrix.mulVec_sub, ← Matrix.mulVec_smul]
          congr 1; ext j; fin_cases j <;> simp
        fin_cases i
        · have hi := congrFun hsub 0
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hMz, Matrix.cons_val_zero,
            mul_zero] at hi
          exact sub_eq_zero.mp hi
        · have hi := congrFun hsub 1
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hMz, Matrix.cons_val_one,
            Matrix.cons_val_zero, mul_zero] at hi
          exact sub_eq_zero.mp hi
      have hMvec : M.mulVec ![w 0, w 1, z] =
          ![M.mulVec ![w 0, w 1, 0] 0, M.mulVec ![w 0, w 1, 0] 1, z] := by
        ext i; fin_cases i
        · exact hM_xy 0
        · exact hM_xy 1
        · exact hM_z (w 0) (w 1) z
      have hev_lhs : eval ![w 0, w 1, z] g' =
          eval w d₂ * z ^ 2 + eval w d₃ * z + eval w d₄ := by
        rw [hg'_eq]; simp only [map_add, map_mul, map_pow, eval_liftXY, hz, hw]
      have hev_rhs : eval ![w 0, w 1, z] g' =
          w 0 ^ 2 * z ^ 2 +
            eval ![M.mulVec ![w 0, w 1, 0] 0, M.mulVec ![w 0, w 1, 0] 1] c₃ * z +
            eval ![M.mulVec ![w 0, w 1, 0] 0, M.mulVec ![w 0, w 1, 0] 1] c₄ := by
        rw [eval_linSubst, hMvec, hg_eq]
        have hz' : eval ![M.mulVec ![w 0, w 1, 0] 0, M.mulVec ![w 0, w 1, 0] 1, z] (X 2) = z := by
          simp
        simp only [map_add, map_mul, map_pow, eval_liftXY, hz']
        have hc₂_val : eval ![M.mulVec ![w 0, w 1, 0] 0, M.mulVec ![w 0, w 1, 0] 1] c₂ =
            w 0 ^ 2 := by
          rw [hc₂_sq]
          simp only [map_pow, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, hM_lin (w 0) (w 1) 0]
        rw [hc₂_val]
      linarith
    have h0 := hpoly_eq 0; have h1 := hpoly_eq 1; have hm1 := hpoly_eq (-1)
    simp only [map_pow, eval_X]; linarith
  have hd₃_disc : ∀ x y : ℝ, eval ![x, y] d₃ ^ 2 ≤ 4 * x ^ 2 * eval ![x, y] d₄ := fun x y ↦
    (quad_real_nonneg_props fun z ↦ by
      have h := hg'_nn ![x, y, z]
      rw [hg'_eq, hd₂_eq] at h
      have hz : eval ![x, y, z] (X 2) = z := by simp
      have hx0 : eval ![x, y] (X 0) = x := by simp
      simpa only [map_add, map_mul, map_pow, eval_liftXY, hz, hx0] using h).2.2
  have hd₃_c03 : d₃.coeff (Finsupp.single 1 3) = 0 := by
    have h01 : eval ![0, 1] d₃ = 0 := by have h := hd₃_disc 0 1; norm_num at h; exact h
    have h1 : (Pi.single (1 : Fin 2) 1 : Fin 2 → ℝ) = ![0, 1] := by ext i; fin_cases i <;> simp
    rw [hd₃_hom.coeff_single_eq_eval 1, h1, h01]
  let Q : MvPolynomial (Fin 2) ℝ :=
    C (d₃.coeff (Finsupp.single 0 3) / 2) * X 0 ^ 2 +
      C (d₃.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) / 2) * X 0 * X 1 +
      C (d₃.coeff (Finsupp.single 0 1 + Finsupp.single 1 2) / 2) * X 1 ^ 2
  have hQ_hom : Q.IsHomogeneous 2 := by
    dsimp [Q]
    have h1 : (C (d₃.coeff (Finsupp.single 0 3) / 2) *
        (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2).IsHomogeneous 2 :=
      ((isHomogeneous_X ℝ (0 : Fin 2)).pow 2).C_mul _
    have h2 : (C (d₃.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) / 2) *
        (X 0 : MvPolynomial (Fin 2) ℝ) * X 1).IsHomogeneous 2 := by
      rw [mul_assoc]; exact ((isHomogeneous_X ℝ (0 : Fin 2)).mul (isHomogeneous_X ℝ 1)).C_mul _
    have h3 : (C (d₃.coeff (Finsupp.single 0 1 + Finsupp.single 1 2) / 2) *
        (X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).IsHomogeneous 2 :=
      ((isHomogeneous_X ℝ (1 : Fin 2)).pow 2).C_mul _
    exact (h1.add h2).add h3
  have hd₃_eq : d₃ = 2 * X 0 * Q := by
    let idx3 : ℕ → Fin 2 →₀ ℕ := fun a ↦ Finsupp.single 0 (3 - a) + Finsupp.single 1 a
    have hidx3 : ∀ a : ℕ, idx3 a 0 = 3 - a ∧ idx3 a 1 = a := fun a ↦
      ⟨by simp [idx3], by simp [idx3]⟩
    have hsub3 : d₃.support ⊆ (Finset.range 4).image idx3 := fun s hs ↦ by
      have hs_deg : s.degree = 3 := by
        rw [Finsupp.degree_eq_weight_one]; exact hd₃_hom (mem_support_iff.mp hs)
      have hsplit : s 0 + s 1 = 3 := by
        simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype, Fin.sum_univ_two] using hs_deg
      refine Finset.mem_image.mpr ⟨s 1, Finset.mem_range.mpr (by omega), ?_⟩
      ext i; fin_cases i
      · have h0 := (hidx3 (s 1)).1; change idx3 (s 1) 0 = s 0; omega
      · exact (hidx3 (s 1)).2
    have hinj3 : Set.InjOn idx3 (Finset.range 4 : Finset ℕ) := fun a₁ _ a₂ _ h ↦ by
      have := DFunLike.congr_fun h 1; rwa [(hidx3 a₁).2, (hidx3 a₂).2] at this
    conv_lhs => rw [d₃.as_sum]
    rw [Finset.sum_subset hsub3 (fun s _ hs ↦ by rw [notMem_support_iff.mp hs, monomial_zero]),
      Finset.sum_image hinj3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, idx3]
    have h30 : Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 0 = Finsupp.single 0 3 := by simp
    have h03 : Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 3 = Finsupp.single 1 3 := by simp
    simp only [h30, h03, hd₃_c03, map_zero, zero_mul, add_zero, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      pow_zero, pow_one, mul_one, add_zero, zero_add]
    dsimp [Q]
    have hC2 : ∀ r : ℝ, (2 : MvPolynomial (Fin 2) ℝ) * C (r / 2) = C r := fun r ↦ by
      rw [← map_ofNat C 2, ← map_mul]; congr 1; ring
    have hexp : (2 : MvPolynomial (Fin 2) ℝ) * X 0 *
        (C (d₃.coeff (Finsupp.single 0 3) / 2) * X 0 ^ 2 +
          C (d₃.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) / 2) * X 0 * X 1 +
          C (d₃.coeff (Finsupp.single 0 1 + Finsupp.single 1 2) / 2) * X 1 ^ 2) =
        (2 * C (d₃.coeff (Finsupp.single 0 3) / 2)) * X 0 ^ 3 +
          (2 * C (d₃.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) / 2)) * X 0 ^ 2 * X 1 +
          (2 * C (d₃.coeff (Finsupp.single 0 1 + Finsupp.single 1 2) / 2)) * X 0 * X 1 ^ 2 := by
      ring
    rw [hexp, hC2, hC2, hC2]; ring
  let R : MvPolynomial (Fin 2) ℝ := d₄ - Q ^ 2
  have hR_hom : R.IsHomogeneous 4 := hd₄_hom.sub (by simpa using hQ_hom.pow 2)
  have hR_nn : ∀ w : Fin 2 → ℝ, 0 ≤ eval w R := fun w ↦ by
    have hne : ∀ t : ℝ, t ≠ 0 → 0 ≤ eval ![t, w 1] R := fun t ht ↦ by
      have hd := hd₃_disc t (w 1)
      rw [hd₃_eq] at hd
      have hx0 : eval ![t, w 1] (X 0) = t := by simp
      simp only [map_mul, map_ofNat, hx0] at hd
      have hfac : 4 * t ^ 2 * (eval ![t, w 1] d₄ - eval ![t, w 1] Q ^ 2) =
          4 * t ^ 2 * eval ![t, w 1] d₄ - (2 * t * eval ![t, w 1] Q) ^ 2 := by ring
      have hmul : 0 ≤ 4 * t ^ 2 * (eval ![t, w 1] d₄ - eval ![t, w 1] Q ^ 2) := by linarith
      have hsub : 0 ≤ eval ![t, w 1] d₄ - eval ![t, w 1] Q ^ 2 :=
        nonneg_of_mul_nonneg_right hmul (by positivity)
      simpa only [R, map_sub, map_pow] using hsub
    have hw : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
    rw [← hw]
    by_cases hw0 : w 0 = 0
    · rw [hw0]
      have hcont : Continuous fun t : ℝ ↦ eval ![t, w 1] R :=
        (MvPolynomial.continuous_eval R).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
      exact ge_of_tendsto (hcont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
        (Filter.Eventually.of_forall fun n ↦ hne _ (by positivity))
    · exact hne (w 0) hw0
  have hR_sos : IsBoundedDegreeSOS 2 (liftXY R) :=
    isBoundedDegreeSOS_liftXY (isBoundedDegreeSOS_two_binary_quartic hR_hom hR_nn)
  have hsq_deg : (X 0 * X 2 + liftXY Q : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
    have hhom : (X 0 * X 2 + liftXY Q : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 :=
      ((isHomogeneous_X ℝ (0 : Fin 3)).mul (isHomogeneous_X ℝ 2)).add
        (isHomogeneous_liftXY hQ_hom)
    by_cases h0 : (X 0 * X 2 + liftXY Q : MvPolynomial (Fin 3) ℝ) = 0
    · simp [h0]
    · rw [hhom.totalDegree h0]
  have hg'_decomp : g' = (X 0 * X 2 + liftXY Q) ^ 2 + liftXY R := by
    rw [hg'_eq, hd₂_eq, hd₃_eq]
    simp only [R, liftXY, map_sub, map_pow, map_mul, map_ofNat, rename_X]
    change X 0 ^ 2 * X 2 ^ 2 + 2 * X 0 * liftXY Q * X 2 + liftXY d₄ =
      (X 0 * X 2 + liftXY Q) ^ 2 + (liftXY d₄ - liftXY Q ^ 2)
    ring
  have hg'_sos : IsBoundedDegreeSOS 2 g' := hg'_decomp ▸ (isBoundedDegreeSOS_sq hsq_deg).add hR_sos
  exact isBoundedDegreeSOS_of_linSubst_inv hMN hg'_sos

private lemma isBoundedDegreeSOS_two_of_std_one_zero {g : MvPolynomial (Fin 3) ℝ}
    (hg : g.IsHomogeneous 4) (hnonneg : ∀ x : Fin 3 → ℝ, 0 ≤ eval x g)
    (he₂ : eval ![0, 0, 1] g = 0) :
    IsBoundedDegreeSOS 2 g := by
  obtain ⟨c₂, c₃, c₄, hc₂_hom, -, hc₄_hom, hg_eq⟩ := decomp_std_one_zero hg hnonneg he₂
  have hquad_nn : ∀ x y z : ℝ,
      0 ≤ eval ![x, y] c₂ * z ^ 2 + eval ![x, y] c₃ * z + eval ![x, y] c₄ := fun x y z ↦ by
    have h := hnonneg ![x, y, z]
    rw [hg_eq] at h
    have hz : eval ![x, y, z] (X 2) = z := by simp
    simpa only [map_add, map_mul, map_pow, eval_liftXY, hz] using h
  have hc₂_nn : ∀ x y : ℝ, 0 ≤ eval ![x, y] c₂ := fun x y ↦
    (quad_real_nonneg_props (hquad_nn x y)).1
  have hdisc_nn : ∀ x y : ℝ, eval ![x, y] c₃ ^ 2 ≤ 4 * eval ![x, y] c₂ * eval ![x, y] c₄ :=
    fun x y ↦ (quad_real_nonneg_props (hquad_nn x y)).2.2
  obtain ⟨a, b, c, hc₂_eq⟩ := binary_quad_coeffs c₂ hc₂_hom
  have habc_nn : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := fun x y ↦ by
    have h := hc₂_nn x y
    rw [hc₂_eq] at h
    have hx0 : eval ![x, y] (X 0) = x := by simp
    have hx1 : eval ![x, y] (X 1) = y := by simp
    simpa only [map_add, map_mul, map_pow, eval_C, hx0, hx1] using h
  obtain ⟨ha_nn, hc_nn, hdisc2⟩ := binary_quad_nonneg_props habc_nn
  rcases eq_or_lt_of_le hdisc2 with hdet0 | hdet_pos
  · by_cases hac0 : a = 0 ∧ c = 0
    · rcases hac0 with ⟨rfl, rfl⟩
      have hb0 : b = 0 := by nlinarith [sq_nonneg b]
      have hc₂_zero : c₂ = 0 := by simp [hc₂_eq, hb0]
      have hc₃_zero : c₃ = 0 := MvPolynomial.funext fun w ↦ by
        have hd := hdisc_nn (w 0) (w 1)
        rw [hc₂_zero, map_zero, mul_zero, zero_mul] at hd
        have hw : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
        rw [hw] at hd
        simpa using sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))
      have hc₄_nn : ∀ w : Fin 2 → ℝ, 0 ≤ eval w c₄ := fun w ↦ by
        have hw : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
        simpa [hw] using hquad_nn (w 0) (w 1) 0
      rw [hg_eq, hc₂_zero, hc₃_zero, map_zero, zero_mul, zero_mul, zero_add, zero_add]
      exact isBoundedDegreeSOS_liftXY (isBoundedDegreeSOS_two_binary_quartic hc₄_hom hc₄_nn)
    · obtain ⟨α, β, hαβ_ne, hc₂_sq⟩ : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
          c₂ = (C α * X 0 + C β * X 1) ^ 2 := by
        by_cases ha0 : a = 0
        · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn fun h0 ↦ hac0 ⟨ha0, h0.symm⟩
          have hb0 : b = 0 := by rw [ha0, zero_mul] at hdet0; exact sq_eq_zero_iff.mp hdet0
          refine ⟨0, Real.sqrt c, Or.inr (Real.sqrt_pos.mpr hc_pos).ne', ?_⟩
          rw [hc₂_eq, ha0, hb0]
          simp only [map_zero, zero_mul, mul_zero, zero_add, mul_pow, ← map_pow, Real.sq_sqrt hc_nn]
        · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
          let sa := Real.sqrt a
          have hsa_ne : sa ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
          have hsa_sq : sa ^ 2 = a := Real.sq_sqrt ha_nn
          refine ⟨sa, b / sa, Or.inl hsa_ne, ?_⟩
          rw [hc₂_eq]
          have hc_eq : (b / sa) ^ 2 = c := by rw [div_pow, hsa_sq, hdet0]; field_simp [ha0]
          have h2b : 2 * (sa * (b / sa)) = 2 * b := by field_simp [hsa_ne]
          calc C a * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + C (2 * b) * X 0 * X 1 +
                  C c * X 1 ^ 2
              = C (sa ^ 2) * X 0 ^ 2 + C (2 * (sa * (b / sa))) * X 0 * X 1 +
                  C ((b / sa) ^ 2) * X 1 ^ 2 := by rw [hsa_sq, h2b, hc_eq]
            _ = (C sa * X 0 + C (b / sa) * X 1) ^ 2 := by
                simp only [map_pow, map_mul, map_ofNat]; ring
      exact isBoundedDegreeSOS_two_of_std_one_zero_rank_one hg hnonneg he₂ hg_eq hαβ_ne hc₂_sq
  · have ha_pos : 0 < a := by
      rcases eq_or_lt_of_le ha_nn with rfl | hpos
      · nlinarith [sq_nonneg b]
      · exact hpos
    let d : ℝ := Real.sqrt (a * c - b ^ 2)
    let sa : ℝ := Real.sqrt a
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
    have hsa_pos : 0 < sa := Real.sqrt_pos.mpr ha_pos
    have hd_sq : d ^ 2 = a * c - b ^ 2 := Real.sq_sqrt (by linarith)
    have hsa_sq : sa ^ 2 = a := Real.sq_sqrt ha_nn
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1 / sa, -b / (sa * d), 0], ![0, sa / d, 0], ![0, 0, 1]]
    let N : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![sa, b / sa, 0], ![0, d / sa, 0], ![0, 0, 1]]
    have hMN : M * N = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, N, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp [hsa_pos.ne', hd_pos.ne']; ring
    have hMz : M.mulVec ![0, 0, 1] = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    let g' := linSubst M g
    have hg'_hom : g'.IsHomogeneous 4 := isHomogeneous_linSubst M hg
    have hg'_nn : ∀ x : Fin 3 → ℝ, 0 ≤ eval x g' := fun x ↦ by
      rw [eval_linSubst]; exact hnonneg _
    have hg'_e₂ : eval ![0, 0, 1] g' = 0 := by rw [eval_linSubst, hMz, he₂]
    obtain ⟨d₂, d₃, d₄, -, hd₃_hom, hd₄_hom, hg'_eq⟩ :=
      decomp_std_one_zero hg'_hom hg'_nn hg'_e₂
    have hd₂_eq : d₂ = X 0 ^ 2 + X 1 ^ 2 := by
      refine MvPolynomial.funext fun w ↦ ?_
      have hM_vec : ∀ z : ℝ, M.mulVec ![w 0, w 1, z] =
          ![w 0 / sa - b * w 1 / (sa * d), sa * w 1 / d, z] := fun z ↦ by
        ext i; fin_cases i <;>
          simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      have hc₂_val : eval ![w 0 / sa - b * w 1 / (sa * d), sa * w 1 / d] c₂ =
          w 0 ^ 2 + w 1 ^ 2 := by
        rw [hc₂_eq]
        have hx0 : eval ![w 0 / sa - b * w 1 / (sa * d), sa * w 1 / d] (X 0) =
            w 0 / sa - b * w 1 / (sa * d) := by simp
        have hx1 : eval ![w 0 / sa - b * w 1 / (sa * d), sa * w 1 / d] (X 1) =
            sa * w 1 / d := by simp
        simp only [map_add, map_mul, map_pow, eval_C, hx0, hx1]
        have hcalc : a * (w 0 / sa - b * w 1 / (sa * d)) ^ 2 +
            2 * b * (w 0 / sa - b * w 1 / (sa * d)) * (sa * w 1 / d) +
            c * (sa * w 1 / d) ^ 2 =
            (a / sa ^ 2) * w 0 ^ 2 + ((a * c - b ^ 2) / d ^ 2) * (a / sa ^ 2) * w 1 ^ 2 := by
          have hs_ne : sa ≠ 0 := hsa_pos.ne'
          have hd_ne : d ≠ 0 := hd_pos.ne'
          rw [← hsa_sq]; field_simp [hs_ne, hd_ne]; ring
        rw [hcalc, hsa_sq, hd_sq, div_self ha_pos.ne', div_self (by linarith : a * c - b ^ 2 ≠ 0)]
        ring
      have hpoly_eq : ∀ z : ℝ,
          eval w d₂ * z ^ 2 + eval w d₃ * z + eval w d₄ =
            (w 0 ^ 2 + w 1 ^ 2) * z ^ 2 +
              eval ![w 0 / sa - b * w 1 / (sa * d), sa * w 1 / d] c₃ * z +
              eval ![w 0 / sa - b * w 1 / (sa * d), sa * w 1 / d] c₄ := fun z ↦ by
        have hw : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
        have hz : eval ![w 0, w 1, z] (X 2) = z := by simp
        have hz' : eval ![w 0 / sa - b * w 1 / (sa * d), sa * w 1 / d, z] (X 2) = z := by simp
        have hl : eval ![w 0, w 1, z] g' = eval w d₂ * z ^ 2 + eval w d₃ * z + eval w d₄ := by
          rw [hg'_eq]; simp only [map_add, map_mul, map_pow, eval_liftXY, hz, hw]
        have hr : eval ![w 0, w 1, z] g' =
            (w 0 ^ 2 + w 1 ^ 2) * z ^ 2 +
              eval ![w 0 / sa - b * w 1 / (sa * d), sa * w 1 / d] c₃ * z +
              eval ![w 0 / sa - b * w 1 / (sa * d), sa * w 1 / d] c₄ := by
          rw [eval_linSubst, hM_vec z, hg_eq]
          simp only [map_add, map_mul, map_pow, eval_liftXY, hz', hc₂_val]
        linarith
      have h0 := hpoly_eq 0; have h1 := hpoly_eq 1; have hm1 := hpoly_eq (-1)
      simp only [map_add, map_pow, eval_X]; linarith
    let S1 : Set (Fin 2 → ℝ) := {u | u 0 ^ 2 + u 1 ^ 2 = 1}
    have hS1_compact : IsCompact S1 := by
      have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      refine hbox.of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const) fun u hu ↦ ?_
      intro i _
      have hu1 : u 0 ^ 2 + u 1 ^ 2 = 1 := hu
      have hb0 : u 0 ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by nlinarith [sq_nonneg (u 1)], by nlinarith [sq_nonneg (u 1)]⟩
      have hb1 : u 1 ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by nlinarith [sq_nonneg (u 0)], by nlinarith [sq_nonneg (u 0)]⟩
      fin_cases i <;> assumption
    let φ : (Fin 2 → ℝ) → ℝ := fun u ↦ eval u d₄ - eval u d₃ ^ 2 / 4
    have hφ_cont : Continuous φ :=
      (MvPolynomial.continuous_eval d₄).sub (((MvPolynomial.continuous_eval d₃).pow 2).div_const 4)
    obtain ⟨u₁, hu₁_mem, hu₁_min⟩ :=
      hS1_compact.exists_isMinOn ⟨![1, 0], by simp [S1]⟩ hφ_cont.continuousOn
    let lam : ℝ := φ u₁
    have hlam_nn : 0 ≤ lam := by
      have h := hg'_nn ![u₁ 0, u₁ 1, -eval u₁ d₃ / 2]
      rw [hg'_eq, hd₂_eq] at h
      have hu_eq : ![u₁ 0, u₁ 1] = u₁ := by ext i; fin_cases i <;> rfl
      have hz : eval ![u₁ 0, u₁ 1, -eval u₁ d₃ / 2] (X 2) = -eval u₁ d₃ / 2 := by simp
      have hu1 : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := hu₁_mem
      simp only [map_add, map_mul, map_pow, eval_liftXY, hz, hu_eq, eval_X, hu1] at h
      dsimp [lam, φ]; linarith
    let g₁ : MvPolynomial (Fin 3) ℝ := g' - C lam * (X 0 ^ 2 + X 1 ^ 2) ^ 2
    have hg₁_hom : g₁.IsHomogeneous 4 := by
      have h2 : ((X 0 : MvPolynomial (Fin 3) ℝ) ^ 2 + X 1 ^ 2).IsHomogeneous 2 :=
        ((isHomogeneous_X ℝ (0 : Fin 3)).pow 2).add ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2)
      exact hg'_hom.sub ((h2.pow 2).C_mul _)
    have hg₁_nn : ∀ x : Fin 3 → ℝ, 0 ≤ eval x g₁ := fun x ↦ by
      let r2 : ℝ := x 0 ^ 2 + x 1 ^ 2
      have hx_eq : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
      have hx0 : eval x (X 0) = x 0 := by simp
      have hx1 : eval x (X 1) = x 1 := by simp
      have hx2 : eval x (X 2) = x 2 := by simp
      have hlift : ∀ q : MvPolynomial (Fin 2) ℝ, eval x (liftXY q) = eval ![x 0, x 1] q :=
        fun q ↦ by conv_lhs => rw [← hx_eq]; exact eval_liftXY q (x 0) (x 1) (x 2)
      rw [show eval x g₁ = r2 * x 2 ^ 2 + eval ![x 0, x 1] d₃ * x 2 +
          eval ![x 0, x 1] d₄ - lam * r2 ^ 2 by
        dsimp [g₁, r2]; rw [hg'_eq, hd₂_eq]
        simp only [map_sub, map_add, map_mul, map_pow, eval_C, hlift, hx0, hx1, hx2, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]]
      rcases eq_or_lt_of_le (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)) : 0 ≤ r2) with
          hr0 | hr_pos
      · have hx00 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have hx10 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have hzero2 : (![x 0, x 1] : Fin 2 → ℝ) = (0 : ℝ) • ![x 0, x 1] := by
          ext i; fin_cases i <;> simp [hx00, hx10]
        have hd3_0 : eval ![x 0, x 1] d₃ = 0 := by rw [hzero2, hd₃_hom.eval_smul]; simp
        have hd4_0 : eval ![x 0, x 1] d₄ = 0 := by rw [hzero2, hd₄_hom.eval_smul]; simp
        have hr0' : r2 = 0 := hr0.symm
        rw [hr0', hd3_0, hd4_0]; norm_num
      · let r : ℝ := Real.sqrt r2
        have hr_gt0 : 0 < r := Real.sqrt_pos.mpr hr_pos
        have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr_pos.le
        let u : Fin 2 → ℝ := ![x 0 / r, x 1 / r]
        have hu_mem : u ∈ S1 := by
          dsimp [S1, u]; rw [div_pow, div_pow, ← add_div, hr_sq]; exact div_self hr_pos.ne'
        have hscale_u : ![x 0, x 1] = r • u := by
          ext i; fin_cases i <;> simp [u, mul_div_cancel₀ _ hr_gt0.ne']
        have hd3_sc : eval ![x 0, x 1] d₃ = r ^ 3 * eval u d₃ := by
          rw [hscale_u, hd₃_hom.eval_smul]
        have hd4_sc : eval ![x 0, x 1] d₄ = r ^ 4 * eval u d₄ := by
          rw [hscale_u, hd₄_hom.eval_smul]
        have hmin_u : lam ≤ φ u := hu₁_min hu_mem
        rw [hd3_sc, hd4_sc, ← hr_sq]
        have hid : r ^ 2 * x 2 ^ 2 + r ^ 3 * eval u d₃ * x 2 + r ^ 4 * eval u d₄ -
            lam * (r ^ 2) ^ 2 =
            r ^ 2 * (x 2 + r * eval u d₃ / 2) ^ 2 + r ^ 4 * (φ u - lam) := by dsimp [φ]; ring
        rw [hid]
        exact add_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg _))
          (mul_nonneg (pow_nonneg hr_gt0.le 4) (sub_nonneg.mpr hmin_u))
    have hg₁_e₂ : eval ![0, 0, 1] g₁ = 0 := by dsimp [g₁]; simp [hg'_e₂]
    let w₁ : Fin 3 → ℝ := ![u₁ 0, u₁ 1, -eval u₁ d₃ / 2]
    have hg₁_w₁ : eval w₁ g₁ = 0 := by
      dsimp [g₁, w₁]; rw [hg'_eq, hd₂_eq]
      have hu_eq : ![u₁ 0, u₁ 1] = u₁ := by ext i; fin_cases i <;> rfl
      have hu1_sq : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := hu₁_mem
      have hx0 : eval ![u₁ 0, u₁ 1, -eval u₁ d₃ / 2] (X 0) = u₁ 0 := by simp
      have hx1 : eval ![u₁ 0, u₁ 1, -eval u₁ d₃ / 2] (X 1) = u₁ 1 := by simp
      have hx2 : eval ![u₁ 0, u₁ 1, -eval u₁ d₃ / 2] (X 2) = -eval u₁ d₃ / 2 := by simp
      simp only [map_sub, map_add, map_mul, map_pow, eval_C, eval_liftXY, hx0, hx1, hx2, hu_eq,
        eval_X, hu1_sq]
      dsimp [lam, φ]; ring
    have he₂_ne0 : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
      have := congrFun h 2; simp at this
    have hindep : ∀ t : ℝ, w₁ ≠ t • ![0, 0, 1] := fun t ht ↦ by
      have h0 := congrFun ht 0; have h1 := congrFun ht 1
      simp only [w₁, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero] at h0 h1
      have hu1_sq : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := hu₁_mem
      rw [h0, h1] at hu1_sq; norm_num at hu1_sq
    have hg₁_sos : IsBoundedDegreeSOS 2 g₁ :=
      isBoundedDegreeSOS_two_of_two_zeros hg₁_hom hg₁_nn he₂_ne0 hindep hg₁_e₂ hg₁_w₁
    have hsq_deg :
        (C (Real.sqrt lam) * ((X 0 : MvPolynomial (Fin 3) ℝ) ^ 2 + X 1 ^ 2)).totalDegree ≤ 2 := by
      have hhom : (C (Real.sqrt lam) *
          ((X 0 : MvPolynomial (Fin 3) ℝ) ^ 2 + X 1 ^ 2)).IsHomogeneous 2 :=
        (((isHomogeneous_X ℝ (0 : Fin 3)).pow 2).add
          ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2)).C_mul _
      by_cases h0 : C (Real.sqrt lam) * ((X 0 : MvPolynomial (Fin 3) ℝ) ^ 2 + X 1 ^ 2) = 0
      · simp [h0]
      · rw [hhom.totalDegree h0]
    have hg'_eq_add : g' = g₁ + (C (Real.sqrt lam) * (X 0 ^ 2 + X 1 ^ 2)) ^ 2 := by
      dsimp [g₁]; rw [mul_pow, ← map_pow, Real.sq_sqrt hlam_nn]; ring
    have hg'_sos : IsBoundedDegreeSOS 2 g' :=
      hg'_eq_add ▸ hg₁_sos.add (isBoundedDegreeSOS_sq hsq_deg)
    exact isBoundedDegreeSOS_of_linSubst_inv hMN hg'_sos

private lemma isBoundedDegreeSOS_two_of_one_zero {g : MvPolynomial (Fin 3) ℝ}
    (hg : g.IsHomogeneous 4) (hnonneg : ∀ x : Fin 3 → ℝ, 0 ≤ eval x g)
    {u : Fin 3 → ℝ} (hu : u ≠ 0) (hu0 : eval u g = 0) :
    IsBoundedDegreeSOS 2 g := by
  obtain ⟨M, N, hMN, -, hMu⟩ := exists_invertible_matrix_fin_three_one hu
  have hg'_sos : IsBoundedDegreeSOS 2 (linSubst M g) :=
    isBoundedDegreeSOS_two_of_std_one_zero (isHomogeneous_linSubst M hg)
      (fun x ↦ by rw [eval_linSubst]; exact hnonneg _)
      (by rw [eval_linSubst, hMu, hu0])
  exact isBoundedDegreeSOS_of_linSubst_inv hMN hg'_sos

/-- **Hilbert's 1888 Theorem for Ternary Quartics (Degree-Bounded SOS)**: every globally
nonnegative homogeneous ternary quartic `f : MvPolynomial (Fin 3) ℝ` (`f.IsHomogeneous 4`) is a
sum of squares of quadratic polynomials (`Optimization.SumOfSquares.IsBoundedDegreeSOS 2 f`). -/
theorem isBoundedDegreeSOS_two_of_isHomogeneous_four_fin_three {f : MvPolynomial (Fin 3) ℝ}
    (hf : f.IsHomogeneous 4) (hnonneg : ∀ x : Fin 3 → ℝ, 0 ≤ eval x f) :
    IsBoundedDegreeSOS 2 f := by
  let S2 : Set (Fin 3 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1}
  have hS2_compact : IsCompact S2 := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hclosed : IsClosed S2 := isClosed_eq (by fun_prop) continuous_const
    refine hbox.of_isClosed_subset hclosed fun x hx ↦ ?_
    intro i _
    have hx1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := hx
    have hb0 : x 0 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)],
        by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]⟩
    have hb1 : x 1 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)],
        by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]⟩
    have hb2 : x 2 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
        by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
    fin_cases i <;> assumption
  have hS2_ne : S2.Nonempty := ⟨![1, 0, 0], by simp [S2]⟩
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    hS2_compact.exists_isMinOn hS2_ne (MvPolynomial.continuous_eval f).continuousOn
  let lam : ℝ := eval v₀ f
  have hlam_nn : 0 ≤ lam := hnonneg v₀
  let q_sph : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
  have hq_hom : q_sph.IsHomogeneous 2 :=
    (((isHomogeneous_X ℝ (0 : Fin 3)).pow 2).add ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2)).add
      ((isHomogeneous_X ℝ (2 : Fin 3)).pow 2)
  let g : MvPolynomial (Fin 3) ℝ := f - C lam * q_sph ^ 2
  have hg_hom : g.IsHomogeneous 4 := hf.sub ((hq_hom.pow 2).C_mul _)
  have hg_nn : ∀ x : Fin 3 → ℝ, 0 ≤ eval x g := fun x ↦ by
    let r2 : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    have hev_q : eval x q_sph = r2 := by simp [q_sph, r2]
    have hev_g : eval x g = eval x f - lam * r2 ^ 2 := by simp [g, hev_q]
    rw [hev_g]
    rcases eq_or_lt_of_le (add_nonneg (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
        (sq_nonneg (x 2)) : 0 ≤ r2) with hr0 | hr_pos
    · have h0_eq : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h1_eq : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h2_eq : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have hx0 : x = 0 := funext fun i ↦ by fin_cases i <;> assumption
      have hr0' : r2 = 0 := hr0.symm
      rw [hx0, hr0']
      have h0 : eval (0 : Fin 3 → ℝ) f = 0 := by
        have := hf.eval_smul 0 (0 : Fin 3 → ℝ)
        simpa using this
      rw [h0]; norm_num
    · let r : ℝ := Real.sqrt r2
      have hr_pos' : 0 < r := Real.sqrt_pos.mpr hr_pos
      have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr_pos.le
      let u : Fin 3 → ℝ := r⁻¹ • x
      have hu_mem : u ∈ S2 := by
        dsimp [S2, u]
        simp only [mul_pow, inv_pow, hr_sq]
        have hid : r2⁻¹ * x 0 ^ 2 + r2⁻¹ * x 1 ^ 2 + r2⁻¹ * x 2 ^ 2 = r2⁻¹ * r2 := by
          dsimp [r2]; ring
        rw [hid, inv_mul_cancel₀ hr_pos.ne']
      have hx_eq : x = r • u := by
        ext i; simp [u, mul_inv_cancel_left₀ hr_pos'.ne']
      have hsc : eval x f = r ^ 4 * eval u f := by rw [hx_eq, hf.eval_smul]
      have hmin_u : lam ≤ eval u f := hv₀_min hu_mem
      rw [hsc, ← hr_sq]
      have hid : r ^ 4 * eval u f - lam * (r ^ 2) ^ 2 = r ^ 4 * (eval u f - lam) := by ring
      rw [hid]
      exact mul_nonneg (pow_nonneg hr_pos'.le 4) (sub_nonneg.mpr hmin_u)
  have hv₀_ne0 : v₀ ≠ 0 := fun h0 ↦ by
    have hv1 : v₀ 0 ^ 2 + v₀ 1 ^ 2 + v₀ 2 ^ 2 = 1 := hv₀_mem
    simp [h0] at hv1
  have hg_v₀ : eval v₀ g = 0 := by
    have hv1 : v₀ 0 ^ 2 + v₀ 1 ^ 2 + v₀ 2 ^ 2 = 1 := hv₀_mem
    simp [g, q_sph, hv1, lam]
  have hg_sos : IsBoundedDegreeSOS 2 g :=
    isBoundedDegreeSOS_two_of_one_zero hg_hom hg_nn hv₀_ne0 hg_v₀
  have hsq_deg : (C (Real.sqrt lam) * q_sph).totalDegree ≤ 2 := by
    have hhom : (C (Real.sqrt lam) * q_sph).IsHomogeneous 2 := hq_hom.C_mul _
    by_cases h0 : C (Real.sqrt lam) * q_sph = 0
    · simp [h0]
    · rw [hhom.totalDegree h0]
  have hf_eq : f = g + (C (Real.sqrt lam) * q_sph) ^ 2 := by
    dsimp [g]; rw [mul_pow, ← map_pow, Real.sq_sqrt hlam_nn]; ring
  exact hf_eq ▸ hg_sos.add (isBoundedDegreeSOS_sq hsq_deg)

/-- **Hilbert's 1888 Theorem for Ternary Quartics**: every globally nonnegative homogeneous ternary
quartic `f : MvPolynomial (Fin 3) ℝ` (`f.IsHomogeneous 4`) is a sum of squares (`IsSumSq f`). -/
theorem isSumSq_of_isHomogeneous_four_fin_three {f : MvPolynomial (Fin 3) ℝ}
    (hf : f.IsHomogeneous 4) (hnonneg : ∀ x : Fin 3 → ℝ, 0 ≤ eval x f) :
    IsSumSq f :=
  (isBoundedDegreeSOS_two_of_isHomogeneous_four_fin_three hf hnonneg).isSumSq

/-- **Hilbert's 1888 Theorem for Bivariate Degree-4 Polynomials (Degree-Bounded SOS)**: every
globally nonnegative bivariate real polynomial `p : MvPolynomial (Fin 2) ℝ` with
`p.totalDegree ≤ 4` satisfies `Optimization.SumOfSquares.IsBoundedDegreeSOS 2 p`. -/
theorem isBoundedDegreeSOS_two_of_totalDegree_le_four_fin_two {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.totalDegree ≤ 4) (hnonneg : ∀ x : Fin 2 → ℝ, 0 ≤ eval x p) :
    IsBoundedDegreeSOS 2 p := by
  obtain ⟨f, hf_hom, hf_dehom⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (2 : Fin 3) hp
  have hf_nn : ∀ x : Fin 3 → ℝ, 0 ≤ eval x f := fun x ↦ by
    have hne : ∀ t : ℝ, t ≠ 0 → 0 ≤ eval ![x 0, x 1, t] f := fun t ht ↦ by
      have hsc : ![x 0, x 1, t] = t • ![x 0 / t, x 1 / t, 1] := by
        ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ht]
      have hins : Fin.insertNth (2 : Fin 3) 1 ![x 0 / t, x 1 / t] = ![x 0 / t, x 1 / t, 1] := by
        ext i; fin_cases i <;> rfl
      rw [hsc, hf_hom.eval_smul, ← hins, ← TauCeti.eval_dehomogenize, hf_dehom]
      exact mul_nonneg (by positivity) (hnonneg _)
    have hx_eq : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    rw [← hx_eq]
    by_cases hx2 : x 2 = 0
    · rw [hx2]
      have hcont : Continuous fun t : ℝ ↦ eval ![x 0, x 1, t] f :=
        (MvPolynomial.continuous_eval f).comp
          (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
      have ht0 : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact ge_of_tendsto (hcont.continuousAt.tendsto.comp ht0)
        (Filter.Eventually.of_forall fun n ↦ hne _ (by positivity))
    · exact hne (x 2) hx2
  obtain ⟨k, h, hdeg, hf_sum⟩ :=
    isBoundedDegreeSOS_two_of_isHomogeneous_four_fin_three hf_hom hf_nn
  refine ⟨k, fun j ↦ TauCeti.dehomogenize (2 : Fin 3) (h j),
    fun j ↦ (TauCeti.totalDegree_dehomogenize_le 2 (h j)).trans (hdeg j), ?_⟩
  rw [← hf_dehom, hf_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_pow _ _ 2

/-- **Hilbert's 1888 Theorem for Bivariate Degree-4 Polynomials**: every globally nonnegative
bivariate real polynomial `p : MvPolynomial (Fin 2) ℝ` with `p.totalDegree ≤ 4` is a sum of squares
(`IsSumSq p`). -/
theorem isSumSq_of_totalDegree_le_four_fin_two {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.totalDegree ≤ 4) (hnonneg : ∀ x : Fin 2 → ℝ, 0 ≤ eval x p) :
    IsSumSq p :=
  (isBoundedDegreeSOS_two_of_totalDegree_le_four_fin_two hp hnonneg).isSumSq

end HilbertQuarticMain

end Optimization.SumOfSquares
