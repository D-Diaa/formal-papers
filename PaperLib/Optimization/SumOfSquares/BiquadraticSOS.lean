module

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Multivariate Degree-2 and Biquadratic `(2, 2)` Sum-of-Squares Polynomials

This module proves two foundational real sum-of-squares (SOS) representation theorems over `ℝ`
needed as elementary building blocks for Hilbert's 1888 ternary-quartic theorem:

1. **Multivariate degree-2 polynomials (`isBoundedDegreeSOS_one_of_totalDegree_le_two`,
   `isSumSq_of_totalDegree_le_two`, `exists_sum_sq_isHomogeneous_one_of_isHomogeneous_two`,
   `isBoundedDegreeSOS_one_of_isHomogeneous_two`)**: every globally nonnegative real polynomial
   `p : MvPolynomial σ ℝ` in finitely many variables of total degree at most `2` is a bounded-degree
   sum of squares of affine linear polynomials (`IsBoundedDegreeSOS 1 p`), proved by forming the
   symmetric `(Option σ) × (Option σ)` extended Gram matrix, establishing positive semidefiniteness
   by projective scaling `t ↦ t^2 * eval (t⁻¹ • y) p`, and factoring via `CFC.sqrt`. Homogeneous
   nonnegative quadratic forms decompose as finite sums of squares of homogeneous linear forms.
2. **Univariate two-squares and biquadratic `(2, 2)` SOS decomposition (`IsBilinearSOS`,
   `isBilinearSOS_of_eval_nonneg`)**: every globally nonnegative biquadratic polynomial
   `A(y) + 2 B(y) z + C(y) z^2` (`A, B, C : Polynomial ℝ` of `natDegree ≤ 2`) is a finite sum of
   squares of bilinear forms `u_j(y) + v_j(y) z` with `natDegree (u_j), natDegree (v_j) ≤ 1`,
   proved by an elementary case analysis on the roots of `A`, affine normalization to `A = X^2 + 1`,
   subtracting the infimum of `C(y) - B(y)^2 / (y^2 + 1)`, and an exact Lagrange-type two-square
   identity when the shifted discriminant has no real root.

## Main declarations

- `Optimization.SumOfSquares.isBoundedDegreeSOS_one_of_totalDegree_le_two`,
  `Optimization.SumOfSquares.isSumSq_of_totalDegree_le_two`,
  `Optimization.SumOfSquares.exists_sum_sq_isHomogeneous_one_of_isHomogeneous_two`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_one_of_isHomogeneous_two`.
- `Optimization.SumOfSquares.exists_uni_sq_add_sq_of_eval_nonneg`,
  `Optimization.SumOfSquares.IsBilinearSOS`,
  `Optimization.SumOfSquares.isBilinearSOS_def`,
  `Optimization.SumOfSquares.isBilinearSOS_iff`,
  `Optimization.SumOfSquares.isBilinearSOS_of_eval_nonneg`.
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Multivariate degree-2 nonnegative polynomials and quadratic forms -/

section DegreeTwo

private lemma isHomogeneous_C_of_zero {σ : Type*} {r : MvPolynomial σ ℝ}
    (hr : r.IsHomogeneous 0) : r = C (eval 0 r) := by
  have htd : r.totalDegree = 0 := (totalDegree_zero_iff_isHomogeneous σ).mpr hr
  have hc := totalDegree_eq_zero_iff_eq_C.mp htd
  have hev : eval 0 r = r.coeff 0 := by conv_lhs => rw [hc]; simp
  rw [hev]
  exact hc

private lemma eq_half_hessian_quadForm_of_isHomogeneous_two {σ : Type*} [Fintype σ]
    {q : MvPolynomial σ ℝ} (hq : q.IsHomogeneous 2) :
    q = ∑ i : σ, ∑ j : σ, C (eval 0 (pderiv i (pderiv j q)) / 2) * X i * X j := by
  have h2q : (2 : ℝ) • q = ∑ j : σ, X j * pderiv j q := by
    simpa [two_smul] using hq.sum_X_mul_pderiv.symm
  have hpj : ∀ j : σ, pderiv j q = ∑ i : σ, X i * C (eval 0 (pderiv i (pderiv j q))) := fun j ↦ by
    have hj1 : (pderiv j q).IsHomogeneous 1 := hq.pderiv
    have hej := hj1.sum_X_mul_pderiv.symm
    rw [one_smul] at hej
    exact hej.trans (Finset.sum_congr rfl fun i _ ↦
      congrArg (X i * ·) (isHomogeneous_C_of_zero hj1.pderiv))
  calc q = (2⁻¹ : ℝ) • ((2 : ℝ) • q) := by rw [smul_smul]; norm_num
    _ = (2⁻¹ : ℝ) • ∑ j : σ, X j * ∑ i : σ, X i * C (eval 0 (pderiv i (pderiv j q))) := by
        rw [h2q]
        exact congrArg ((2⁻¹ : ℝ) • ·) (Finset.sum_congr rfl fun j _ ↦ congrArg (X j * ·) (hpj j))
    _ = ∑ j : σ, ∑ i : σ, C (eval 0 (pderiv i (pderiv j q)) / 2) * X i * X j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_eq_C_mul, div_eq_mul_inv, map_mul]
        ring
    _ = ∑ i : σ, ∑ j : σ, C (eval 0 (pderiv i (pderiv j q)) / 2) * X i * X j := Finset.sum_comm

private lemma eq_sum_homogeneousComponents_le_two {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 2) :
    p = C (p.coeff 0) + ∑ i : σ, C (p.coeff (Finsupp.single i 1)) * X i +
      homogeneousComponent 2 p := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent p]
  have hsub : Finset.range (p.totalDegree + 1) ⊆ Finset.range 3 :=
    Finset.range_subset_range.mpr (Nat.succ_le_succ hp)
  have hsum3 : ∑ i ∈ Finset.range (p.totalDegree + 1), homogeneousComponent i p =
      ∑ i ∈ Finset.range 3, homogeneousComponent i p :=
    Finset.sum_subset hsub fun i _ hi ↦
      homogeneousComponent_eq_zero i p (by simp only [Finset.mem_range, not_lt] at hi; omega)
  rw [hsum3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : homogeneousComponent 0 p = C (p.coeff 0) := by
    have htd0 : (homogeneousComponent 0 p).totalDegree = 0 :=
      (totalDegree_zero_iff_isHomogeneous σ).mpr (homogeneousComponent_isHomogeneous 0 p)
    rw [totalDegree_eq_zero_iff_eq_C.mp htd0, coeff_homogeneousComponent]
    simp
  have h1 : homogeneousComponent 1 p = ∑ i : σ, C (p.coeff (Finsupp.single i 1)) * X i := by
    rw [MvPolynomial.homogeneousComponent_one_eq_sum p]
    exact Finset.sum_congr rfl fun i _ ↦ smul_eq_C_mul _ _
  rw [h0, h1]

private noncomputable def quadExtendedMatrix {σ : Type*} (p : MvPolynomial σ ℝ) :
    Matrix (Option σ) (Option σ) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | none, none => p.coeff 0
    | none, some j => p.coeff (Finsupp.single j 1) / 2
    | some i, none => p.coeff (Finsupp.single i 1) / 2
    | some i, some j => eval 0 (pderiv i (pderiv j (homogeneousComponent 2 p))) / 2

private lemma quadExtendedMatrix_isSymm {σ : Type*} (p : MvPolynomial σ ℝ) :
    (quadExtendedMatrix p).IsSymm := by
  ext u v
  cases u with
  | none => cases v <;> rfl
  | some i =>
    cases v with
    | none => rfl
    | some j => simp only [Matrix.transpose_apply, quadExtendedMatrix, Matrix.of_apply, pderiv_comm]

private lemma eq_quadExtended_form {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree ≤ 2) :
    p = ∑ u : Option σ, ∑ v : Option σ,
      C (quadExtendedMatrix p u v) * Option.elim u 1 X * Option.elim v 1 X := by
  conv_lhs =>
    rw [eq_sum_homogeneousComponents_le_two hp,
      eq_half_hessian_quadForm_of_isHomogeneous_two (homogeneousComponent_isHomogeneous 2 p)]
  simp only [Fintype.sum_option, Option.elim, quadExtendedMatrix, Matrix.of_apply,
    mul_one, Finset.sum_add_distrib]
  have hlin : (∑ i : σ, C (p.coeff (Finsupp.single i 1) / 2) * (X i : MvPolynomial σ ℝ)) +
      ∑ i : σ, C (p.coeff (Finsupp.single i 1) / 2) * X i =
      ∑ i : σ, C (p.coeff (Finsupp.single i 1)) * X i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_mul, ← map_add, add_halves]
  have hgoal : C (p.coeff 0) +
      (∑ x : σ, C (p.coeff (Finsupp.single x 1) / 2) * (X x : MvPolynomial σ ℝ)) +
      ((∑ x : σ, C (p.coeff (Finsupp.single x 1) / 2) * X x) +
        ∑ x : σ, ∑ x_1 : σ,
          C (eval 0 (pderiv x (pderiv x_1 (homogeneousComponent 2 p))) / 2) * X x * X x_1) =
      C (p.coeff 0) +
        ((∑ x : σ, C (p.coeff (Finsupp.single x 1) / 2) * X x) +
          ∑ x : σ, C (p.coeff (Finsupp.single x 1) / 2) * X x) +
        ∑ x : σ, ∑ x_1 : σ,
          C (eval 0 (pderiv x (pderiv x_1 (homogeneousComponent 2 p))) / 2) * X x * X x_1 := by
    ring
  rw [hgoal, hlin]

private lemma dotProduct_quadExtendedMatrix_mulVec {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (w : Option σ → ℝ) :
    dotProduct w ((quadExtendedMatrix p).mulVec w) =
      w none ^ 2 * p.coeff 0 + w none * (∑ i : σ, p.coeff (Finsupp.single i 1) * w (some i)) +
        eval (fun i ↦ w (some i)) (homogeneousComponent 2 p) := by
  have hev2 : eval (fun i ↦ w (some i)) (homogeneousComponent 2 p) =
      ∑ i : σ, ∑ j : σ,
        eval 0 (pderiv i (pderiv j (homogeneousComponent 2 p))) / 2 * w (some i) * w (some j) := by
    conv_lhs =>
      rw [eq_half_hessian_quadForm_of_isHomogeneous_two (homogeneousComponent_isHomogeneous 2 p)]
    simp [map_sum]
  rw [hev2]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, quadExtendedMatrix, Matrix.of_apply,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : (∑ i : σ, w none * (p.coeff (Finsupp.single i 1) / 2 * w (some i))) +
      ∑ i : σ, w (some i) * (p.coeff (Finsupp.single i 1) / 2 * w none) =
      ∑ i : σ, w none * (p.coeff (Finsupp.single i 1) * w (some i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ x : σ, ∑ x_1 : σ, w (some x) *
      (eval 0 (pderiv x (pderiv x_1 (homogeneousComponent 2 p))) / 2 * w (some x_1)) =
      ∑ i : σ, ∑ j : σ,
        eval 0 (pderiv i (pderiv j (homogeneousComponent 2 p))) / 2 * w (some i) * w (some j) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h2]
  linarith [h1]

private lemma eval_scale_quad {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree ≤ 2) {t : ℝ} (ht : t ≠ 0) (y : σ → ℝ) :
    t ^ 2 * eval (t⁻¹ • y) p =
      t ^ 2 * p.coeff 0 + t * (∑ i : σ, p.coeff (Finsupp.single i 1) * y i) +
        eval y (homogeneousComponent 2 p) := by
  conv_lhs => rw [eq_sum_homogeneousComponents_le_two hp]
  rw [map_add, map_add, eval_C, map_sum, (homogeneousComponent_isHomogeneous 2 p).eval_smul]
  simp only [smul_eq_mul, map_mul, eval_C, eval_X, Pi.smul_apply]
  have hlin : t ^ 2 * ∑ i : σ, p.coeff (Finsupp.single i 1) * (t⁻¹ * y i) =
      t * ∑ i : σ, p.coeff (Finsupp.single i 1) * y i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [ht]
  have hquad : t ^ 2 * ((t⁻¹) ^ 2 * eval y (homogeneousComponent 2 p)) =
      eval y (homogeneousComponent 2 p) := by field_simp [ht]
  linarith

private lemma posSemidef_quadExtendedMatrix {σ : Type*} [Finite σ]
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 2) (hnonneg : ∀ x : σ → ℝ, 0 ≤ eval x p) :
    (quadExtendedMatrix p).PosSemidef := by
  cases nonempty_fintype σ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (quadExtendedMatrix_isSymm p)) fun w ↦ ?_
  rw [star_trivial, dotProduct_quadExtendedMatrix_mulVec]
  by_cases hw0 : w none = 0
  · have hzero : w none ^ 2 * p.coeff 0 +
        w none * (∑ i : σ, p.coeff (Finsupp.single i 1) * w (some i)) +
        eval (fun i ↦ w (some i)) (homogeneousComponent 2 p) =
        eval (fun i ↦ w (some i)) (homogeneousComponent 2 p) := by rw [hw0]; ring
    rw [hzero]
    have hscale : ∀ n : ℕ, 0 ≤
        (1 / ((n : ℝ) + 1)) ^ 2 * p.coeff 0 +
          (1 / ((n : ℝ) + 1)) * (∑ i : σ, p.coeff (Finsupp.single i 1) * w (some i)) +
          eval (fun i ↦ w (some i)) (homogeneousComponent 2 p) := fun n ↦ by
      have ht_ne : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
      rw [← eval_scale_quad hp ht_ne]
      exact mul_nonneg (sq_nonneg _) (hnonneg _)
    have ht0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto (by simpa using ((ht0.pow 2).mul_const (p.coeff 0) |>.add
      (ht0.mul_const _)).add tendsto_const_nhds) (Filter.Eventually.of_forall hscale)
  · rw [← eval_scale_quad hp hw0]
    exact mul_nonneg (sq_nonneg _) (hnonneg _)

/-- **Multivariate Degree-2 Sum-of-Squares Theorem**: over finitely many variables (`[Finite σ]`),
every multivariate real polynomial `p : MvPolynomial σ ℝ` of total degree at most `2` that is
everywhere nonnegative on `σ → ℝ` is a sum of squares of polynomials of total degree at most `1`
(`Optimization.SumOfSquares.IsBoundedDegreeSOS 1 p`). -/
theorem isBoundedDegreeSOS_one_of_totalDegree_le_two {σ : Type*} [Finite σ]
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 2) (hnonneg : ∀ x : σ → ℝ, 0 ≤ eval x p) :
    IsBoundedDegreeSOS 1 p := by
  classical
  cases nonempty_fintype σ
  let M := quadExtendedMatrix p
  have hM : M.PosSemidef := posSemidef_quadExtendedMatrix hp hnonneg
  open scoped MatrixOrder in
  let R := CFC.sqrt M
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)
  have hR_symm : ∀ u v, R u v = R v u := fun u v ↦ by
    have := congrFun (congrFun hR_psd.isHermitian v) u
    simpa only [Matrix.conjTranspose_apply, star_trivial] using this
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  let e := Fintype.equivFin (Option σ)
  let h : Fin (Fintype.card (Option σ)) → MvPolynomial σ ℝ :=
    fun k ↦ ∑ u : Option σ, C (R (e.symm k) u) * Option.elim u 1 X
  have hh_deg : ∀ k, (h k).totalDegree ≤ 1 := fun k ↦ by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun u _ ↦ ?_)
    cases u with
    | none => simp
    | some i => exact (totalDegree_mul _ _).trans (by simp)
  refine ⟨Fintype.card (Option σ), h, hh_deg, ?_⟩
  conv_lhs => rw [eq_quadExtended_form hp]
  have hsum_eq : ∑ k : Fin (Fintype.card (Option σ)), h k ^ 2 =
      ∑ w : Option σ, (∑ u : Option σ, C (R w u) * Option.elim u 1 X) ^ 2 :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [hsum_eq]
  have hexpand : ∑ w : Option σ, (∑ u : Option σ, C (R w u) * Option.elim u 1 X) ^ 2 =
      ∑ u : Option σ, ∑ v : Option σ,
        (∑ w : Option σ, C (R w u * R w v)) * Option.elim u 1 X * Option.elim v 1 X := by
    calc ∑ w : Option σ, (∑ u : Option σ, C (R w u) * Option.elim u 1 X) ^ 2
        = ∑ w : Option σ, ∑ u : Option σ, ∑ v : Option σ,
            C (R w u * R w v) * Option.elim u 1 X * Option.elim v 1 X :=
          Finset.sum_congr rfl fun w _ ↦ by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ ↦ by rw [map_mul]; ring
      _ = ∑ u : Option σ, ∑ w : Option σ, ∑ v : Option σ,
            C (R w u * R w v) * Option.elim u 1 X * Option.elim v 1 X := Finset.sum_comm
      _ = ∑ u : Option σ, ∑ v : Option σ, ∑ w : Option σ,
            C (R w u * R w v) * Option.elim u 1 X * Option.elim v 1 X :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : Option σ, ∑ v : Option σ,
            (∑ w : Option σ, C (R w u * R w v)) * Option.elim u 1 X * Option.elim v 1 X :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp only [Finset.sum_mul]
  rw [hexpand]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hentry : M u v = ∑ w : Option σ, R w u * R w v := by
    have := congrFun (congrFun hRR u) v
    simp only [Matrix.mul_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hR_symm u w]
  rw [← map_sum, ← hentry]

/-- Over finitely many variables (`[Finite σ]`), every multivariate real polynomial of total degree
at most `2` that is everywhere nonnegative on `σ → ℝ` is a sum of squares (`IsSumSq`). -/
theorem isSumSq_of_totalDegree_le_two {σ : Type*} [Finite σ]
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 2) (hnonneg : ∀ x : σ → ℝ, 0 ≤ eval x p) :
    IsSumSq p :=
  (isBoundedDegreeSOS_one_of_totalDegree_le_two hp hnonneg).isSumSq

private lemma homogeneousComponent_two_mul_sq {σ : Type*} {d : ℕ} {f : MvPolynomial σ ℝ}
    (hf : f.totalDegree ≤ d) :
    homogeneousComponent (2 * d) (f ^ 2) = homogeneousComponent d f ^ 2 := by
  classical
  ext s
  rw [coeff_homogeneousComponent, sq, sq, coeff_mul, coeff_mul]
  by_cases hs : s.degree = 2 * d
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdeg_sum : x.1.degree + x.2.degree = 2 * d := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hs]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = d
    · have h2 : x.2.degree = d := by omega
      simp [h1, h2]
    · by_cases h1lt : d < x.1.degree
      · have hc1 : f.coeff x.1 = 0 := coeff_eq_zero_of_totalDegree_lt (hf.trans_lt h1lt)
        simp [h1, hc1]
      · have h2lt : d < x.2.degree := by omega
        have hc2 : f.coeff x.2 = 0 := coeff_eq_zero_of_totalDegree_lt (hf.trans_lt h2lt)
        simp [h1, ne_of_gt h2lt, hc2]
  · simp only [hs, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = d
    · have h2 : x.2.degree ≠ d := fun h2 ↦ hs <| by
        rw [← Finset.mem_antidiagonal.mp hx, map_add, h1, h2, two_mul]
      simp [h2]
    · simp [h1]

/-- **Homogeneous Quadratic Form SOS Decomposition**: over finitely many variables (`[Finite σ]`),
every nonnegative homogeneous quadratic form `q : MvPolynomial σ ℝ` (`q.IsHomogeneous 2`) is a
finite sum of squares of homogeneous linear forms (`IsHomogeneous · 1`). -/
theorem exists_sum_sq_isHomogeneous_one_of_isHomogeneous_two {σ : Type*} [Finite σ]
    {q : MvPolynomial σ ℝ} (hq : q.IsHomogeneous 2) (hnonneg : ∀ x : σ → ℝ, 0 ≤ eval x q) :
    ∃ (k : ℕ) (h : Fin k → MvPolynomial σ ℝ),
      (∀ j, (h j).IsHomogeneous 1) ∧ q = ∑ j, h j ^ 2 := by
  have htd : q.totalDegree ≤ 2 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [hq.totalDegree hq0]
  obtain ⟨k, h, hdeg, hsum⟩ := isBoundedDegreeSOS_one_of_totalDegree_le_two htd hnonneg
  refine ⟨k, fun j ↦ homogeneousComponent 1 (h j),
    fun j ↦ homogeneousComponent_isHomogeneous 1 (h j), ?_⟩
  have h2 : homogeneousComponent 2 q = q := (homogeneousComponent_of_mem hq).trans (ite_eq_left rfl)
  conv_lhs => rw [← h2, hsum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simpa using homogeneousComponent_two_mul_sq (hdeg j)

/-- Over finitely many variables (`[Finite σ]`), every nonnegative homogeneous quadratic form
`q : MvPolynomial σ ℝ` (`q.IsHomogeneous 2`) satisfies `IsBoundedDegreeSOS 1 q`. -/
theorem isBoundedDegreeSOS_one_of_isHomogeneous_two {σ : Type*} [Finite σ]
    {q : MvPolynomial σ ℝ} (hq : q.IsHomogeneous 2) (hnonneg : ∀ x : σ → ℝ, 0 ≤ eval x q) :
    IsBoundedDegreeSOS 1 q := by
  have htd : q.totalDegree ≤ 2 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [hq.totalDegree hq0]
  exact isBoundedDegreeSOS_one_of_totalDegree_le_two htd hnonneg

end DegreeTwo

/-! ### Univariate two-squares and biquadratic `(2, 2)` SOS decomposition -/

section Biquadratic

private lemma exists_sq_add_sq_mul {P Q : Polynomial ℝ}
    (hP : ∃ u v : Polynomial ℝ, P = u ^ 2 + v ^ 2)
    (hQ : ∃ u v : Polynomial ℝ, Q = u ^ 2 + v ^ 2) :
    ∃ u v : Polynomial ℝ, P * Q = u ^ 2 + v ^ 2 := by
  rcases hP with ⟨u₁, v₁, rfl⟩
  rcases hQ with ⟨u₂, v₂, rfl⟩
  exact ⟨u₁ * u₂ - v₁ * v₂, u₁ * v₂ + v₁ * u₂, by ring⟩

private lemma exists_sq_factor_of_eval_nonneg_of_root {P : Polynomial ℝ} (hP0 : P ≠ 0)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P.eval x) {r : ℝ} (hr_root : P.IsRoot r) :
    ∃ Q₂ : Polynomial ℝ, P = (Polynomial.X - Polynomial.C r) ^ 2 * Q₂ ∧
      Q₂.natDegree + 2 = P.natDegree ∧ ∀ x : ℝ, 0 ≤ Q₂.eval x := by
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
  have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hP0 (by simp [hQ₁, h0])
  have hdeg_Q₁ : Q₁.natDegree + 1 = P.natDegree := by
    rw [hQ₁, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ₁_ne,
      Polynomial.natDegree_X_sub_C, add_comm]
  have hQ₁_root : Q₁.IsRoot r := by
    rw [Polynomial.IsRoot.def]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨δ, hδ_pos, hball⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt Q₁.continuous continuous_const) r hlt
      have hu_mem : r + δ / 2 ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      have hPu := hP_nonneg (r + δ / 2)
      rw [hQ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hPu
      linarith [mul_neg_of_pos_of_neg (by linarith : 0 < r + δ / 2 - r) (hball hu_mem)]
    · obtain ⟨δ, hδ_pos, hball⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt continuous_const Q₁.continuous) r hgt
      have hu_mem : r - δ / 2 ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, show r - δ / 2 - r = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      have hPu := hP_nonneg (r - δ / 2)
      rw [hQ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hPu
      linarith [mul_neg_of_neg_of_pos (by linarith : r - δ / 2 - r < 0) (hball hu_mem)]
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁_root
  have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦ hQ₁_ne (by simp [hQ₂, h0])
  have hdeg_Q₂ : Q₂.natDegree + 1 = Q₁.natDegree := by
    rw [hQ₂, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ₂_ne,
      Polynomial.natDegree_X_sub_C, add_comm]
  have hP_fac : P = (Polynomial.X - Polynomial.C r) ^ 2 * Q₂ := by rw [hQ₁, hQ₂]; ring
  have hQ₂_ne_r : ∀ x : ℝ, x ≠ r → 0 ≤ Q₂.eval x := fun x hne ↦ by
    have hprod := hP_nonneg x
    rw [hP_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hprod
    exact nonneg_of_mul_nonneg_right hprod (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  refine ⟨Q₂, hP_fac, by omega, fun x ↦ ?_⟩
  rcases eq_or_ne x r with rfl | hxr
  · have ht0 : Filter.Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (x + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at ht0
    exact ge_of_tendsto (Q₂.continuous.continuousAt.tendsto.comp ht0)
      (Filter.Eventually.of_forall fun n ↦
        hQ₂_ne_r _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
  · exact hQ₂_ne_r x hxr

private lemma exists_quad_factor_of_eval_nonneg_of_complex_root {P : Polynomial ℝ} (hP0 : P ≠ 0)
    (hP_nonneg : ∀ x : ℝ, 0 ≤ P.eval x) {z : ℂ} (hz : Polynomial.aeval z P = 0)
    (hzim : z.im ≠ 0) :
    ∃ Q : Polynomial ℝ,
      P = ((Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C z.im ^ 2) * Q ∧
        Q.natDegree + 2 = P.natDegree ∧ ∀ x : ℝ, 0 ≤ Q.eval x := by
  let q : Polynomial ℝ := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
  have hq_monic : q.Monic := ((Polynomial.monic_X_sub_C z.re).pow 2).add_of_left
    (Polynomial.degree_C_le.trans_lt (by
      rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]; decide))
  have hq_deg : q.natDegree = 2 := by
    dsimp only [q]
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hq_ne_one : q ≠ 1 := fun h1 ↦ by simpa [hq_deg] using congrArg Polynomial.natDegree h1
  have hdiv_eq := Polynomial.modByMonic_add_div P q
  have hrem_deg : (P %ₘ q).natDegree < 2 :=
    hq_deg ▸ Polynomial.natDegree_modByMonic_lt P hq_monic hq_ne_one
  let R_rem : Polynomial ℝ := P %ₘ q
  have hR_eq : R_rem = Polynomial.C (R_rem.coeff 0) + Polynomial.C (R_rem.coeff 1) * Polynomial.X :=
    by
      ext m
      rcases m with _ | _ | m
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (show R_rem.natDegree < m + 2 by dsimp only [R_rem]; omega)]
        simp [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero _)]
  have hqz : Polynomial.aeval z q = 0 := by
    dsimp only [q]
    simp only [map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
    have hsub : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [show z.re • (1 : ℂ) = (z.re : ℂ) by simp, hsub]
    ring_nf
    simp [Complex.I_sq]
  have hRz : (R_rem.coeff 0 : ℂ) + (R_rem.coeff 1 : ℂ) * z = 0 := by
    have h := congrArg (Polynomial.aeval z) hdiv_eq
    rw [map_add, map_mul, hqz, zero_mul, add_zero, hz] at h
    change Polynomial.aeval z R_rem = 0 at h
    rw [hR_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at h
    simpa [Algebra.algebraMap_eq_smul_one] using h
  have hr₁_zero : R_rem.coeff 1 = 0 := by
    have him := congrArg Complex.im hRz
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, Complex.zero_im] at him
    exact (mul_eq_zero.mp him).resolve_right hzim
  have hr₀_zero : R_rem.coeff 0 = 0 := Complex.ofReal_eq_zero.mp <| by
    rw [hr₁_zero, Complex.ofReal_zero, zero_mul, add_zero] at hRz; exact hRz
  have hP_fac : P = q * (P /ₘ q) := by
    have hR0 : P %ₘ q = 0 := by
      dsimp only [R_rem] at hR_eq hr₀_zero hr₁_zero
      rw [hR_eq, hr₀_zero, hr₁_zero, map_zero, zero_mul, add_zero]
    rwa [hR0, zero_add, eq_comm] at hdiv_eq
  let Q : Polynomial ℝ := P /ₘ q
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP0 (by rw [hP_fac]; exact mul_eq_zero_of_right q h0)
  have hdeg_Q : Q.natDegree + 2 = P.natDegree := by
    rw [hP_fac, Polynomial.natDegree_mul hq_monic.ne_zero hQ_ne, hq_deg, add_comm]
  have hq_form : q = (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C z.im ^ 2 := by
    dsimp only [q]; rw [Polynomial.C.map_pow]
  refine ⟨Q, hq_form ▸ hP_fac, hdeg_Q, fun x ↦ ?_⟩
  have hprod := hP_nonneg x
  rw [hP_fac, Polynomial.eval_mul] at hprod
  refine nonneg_of_mul_nonneg_right hprod ?_
  dsimp only [q]
  rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hzim)

private lemma natDegree_sq_add_sq_uni (u v : Polynomial ℝ) :
    (u ^ 2 + v ^ 2).natDegree = 2 * max u.natDegree v.natDegree := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hdu : (u ^ 2).natDegree = 2 * u.natDegree := by simp
  have hdv : (v ^ 2).natDegree = 2 * v.natDegree := by simp
  rcases lt_trichotomy u.natDegree v.natDegree with hlt | heq | hgt
  · rw [max_eq_right hlt.le,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hdv]
  · rw [heq, max_self]
    have hduv : (u ^ 2).natDegree = (v ^ 2).natDegree := by omega
    refine le_antisymm ((Polynomial.natDegree_add_le _ _).trans (by rw [hdu, hdv, heq]; simp)) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_add, ← hdv, ← hduv, Polynomial.coeff_natDegree, hduv,
      Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_pow]
    exact (add_pos (sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hu))
      (sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hv))).ne'
  · rw [max_eq_left hgt.le,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hdu]

/-- **Degree-Bounded Univariate Sum of Two Squares**: every real univariate polynomial
`P : Polynomial ℝ` of degree at most `2 * k` that is everywhere nonnegative on `ℝ` decomposes as
`P = u ^ 2 + v ^ 2` with `u.natDegree ≤ k` and `v.natDegree ≤ k`. -/
theorem exists_uni_sq_add_sq_of_eval_nonneg {k : ℕ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ 2 * k) (hP : ∀ x : ℝ, 0 ≤ P.eval x) :
    ∃ u v : Polynomial ℝ, u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ P = u ^ 2 + v ^ 2 := by
  have hex : ∃ u v : Polynomial ℝ, P = u ^ 2 + v ^ 2 := by
    suffices hrec : ∀ (d : ℕ) (Q : Polynomial ℝ), Q.natDegree ≤ d →
        (∀ x : ℝ, 0 ≤ Q.eval x) → ∃ u v : Polynomial ℝ, Q = u ^ 2 + v ^ 2 from
      hrec P.natDegree P le_rfl hP
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro Q hd hQ_nonneg
      by_cases hQ0 : Q = 0
      · exact ⟨0, 0, by simp [hQ0]⟩
      rcases Nat.eq_zero_or_pos Q.natDegree with hdeg0 | hdeg_pos
      · let c : ℝ := Q.coeff 0
        have hc_eq : Q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : 0 ≤ c := by have h0 := hQ_nonneg 0; rwa [hc_eq, Polynomial.eval_C] at h0
        exact ⟨Polynomial.C (Real.sqrt c), 0,
          by rw [hc_eq, ← Polynomial.C.map_pow, Real.sq_sqrt hc0]; ring⟩
      · let Q_c : Polynomial ℂ := Q.map (algebraMap ℝ ℂ)
        have hQc_deg : 0 < Q_c.degree := by
          rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
            Polynomial.degree_eq_natDegree hQ0]
          exact_mod_cast hdeg_pos
        obtain ⟨z, hz⟩ := Complex.exists_root hQc_deg
        by_cases hzim : z.im = 0
        · let r : ℝ := z.re
          have hz_eq : z = (r : ℂ) := Complex.ext rfl hzim
          have hr_root : Q.IsRoot r := by
            have hc : Q_c.eval ((algebraMap ℝ ℂ) r) = 0 := by simpa [hz_eq] using hz
            rw [Polynomial.eval_map, Polynomial.eval₂_hom] at hc
            exact (algebraMap ℝ ℂ).injective (by simpa using hc)
          obtain ⟨Q₂, hQ_fac, hdeg_Q₂, hQ₂_nonneg⟩ :=
            exists_sq_factor_of_eval_nonneg_of_root hQ0 hQ_nonneg hr_root
          rw [hQ_fac]
          exact exists_sq_add_sq_mul ⟨Polynomial.X - Polynomial.C r, 0, by ring⟩
            (ih Q₂.natDegree (by omega) Q₂ le_rfl hQ₂_nonneg)
        · have hQz : Polynomial.aeval z Q = 0 := by
            rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
          obtain ⟨R, hQ_fac, hdeg_R, hR_nonneg⟩ :=
            exists_quad_factor_of_eval_nonneg_of_complex_root hQ0 hQ_nonneg hQz hzim
          rw [hQ_fac]
          exact exists_sq_add_sq_mul ⟨Polynomial.X - Polynomial.C z.re, Polynomial.C z.im, rfl⟩
            (ih R.natDegree (by omega) R le_rfl hR_nonneg)
  obtain ⟨u, v, rfl⟩ := hex
  rw [natDegree_sq_add_sq_uni] at hdeg
  have hmax : max u.natDegree v.natDegree ≤ k := by omega
  exact ⟨u, v, (le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax, rfl⟩

/-- A biquadratic polynomial `A(y) + 2 B(y) z + C(y) z^2` (`A, B, C : Polynomial ℝ`) is a
*bilinear sum of squares* (`IsBilinearSOS A B C`) if it can be expressed as a finite sum
`∑ j, (u_j(y) + v_j(y) z)^2` with `natDegree (u_j) ≤ 1` and `natDegree (v_j) ≤ 1`. -/
def IsBilinearSOS (A B C : Polynomial ℝ) : Prop :=
  ∃ (k : ℕ) (u v : Fin k → Polynomial ℝ),
    (∀ j, (u j).natDegree ≤ 1) ∧ (∀ j, (v j).natDegree ≤ 1) ∧
      ∀ y z : ℝ, A.eval y + 2 * B.eval y * z + C.eval y * z ^ 2 =
        ∑ j : Fin k, ((u j).eval y + (v j).eval y * z) ^ 2

/-- Definitional formula for `Optimization.SumOfSquares.IsBilinearSOS`. -/
theorem isBilinearSOS_def (A B C : Polynomial ℝ) :
    IsBilinearSOS A B C =
      (∃ (k : ℕ) (u v : Fin k → Polynomial ℝ),
        (∀ j, (u j).natDegree ≤ 1) ∧ (∀ j, (v j).natDegree ≤ 1) ∧
          ∀ y z : ℝ, A.eval y + 2 * B.eval y * z + C.eval y * z ^ 2 =
            ∑ j : Fin k, ((u j).eval y + (v j).eval y * z) ^ 2) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsBilinearSOS`. -/
@[simp, grind =] theorem isBilinearSOS_iff {A B C : Polynomial ℝ} :
    IsBilinearSOS A B C ↔
      ∃ (k : ℕ) (u v : Fin k → Polynomial ℝ),
        (∀ j, (u j).natDegree ≤ 1) ∧ (∀ j, (v j).natDegree ≤ 1) ∧
          ∀ y z : ℝ, A.eval y + 2 * B.eval y * z + C.eval y * z ^ 2 =
            ∑ j : Fin k, ((u j).eval y + (v j).eval y * z) ^ 2 := Iff.rfl

private lemma biquadratic_C_nonneg {A B C : Polynomial ℝ}
    (hnonneg : ∀ y z : ℝ, 0 ≤ A.eval y + 2 * B.eval y * z + C.eval y * z ^ 2) (y : ℝ) :
    0 ≤ C.eval y := by
  by_contra hlt
  push Not at hlt
  let z : ℝ := max 1 ((|A.eval y| + 2 * |B.eval y| + 1) / (-C.eval y))
  have hz1 : 1 ≤ z := le_max_left _ _
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  have hz_bound : |A.eval y| + 2 * |B.eval y| + 1 ≤ z * (-C.eval y) :=
    (div_le_iff₀ (by linarith)).mp (le_max_right _ _)
  have hmul : (|A.eval y| + 2 * |B.eval y| + 1) * z ≤ (-C.eval y) * z ^ 2 := by
    calc (|A.eval y| + 2 * |B.eval y| + 1) * z
        ≤ (z * (-C.eval y)) * z := mul_le_mul_of_nonneg_right hz_bound hz_pos.le
      _ = (-C.eval y) * z ^ 2 := by ring
  have ha_le : A.eval y ≤ |A.eval y| * z := by
    calc A.eval y ≤ |A.eval y| * 1 := by rw [mul_one]; exact le_abs_self _
      _ ≤ |A.eval y| * z := mul_le_mul_of_nonneg_left hz1 (abs_nonneg _)
  have hb_le : 2 * B.eval y * z ≤ 2 * |B.eval y| * z := by
    have := le_abs_self (B.eval y)
    nlinarith
  nlinarith [hnonneg y z]

private lemma biquadratic_nonneg_props {A B C : Polynomial ℝ}
    (hnonneg : ∀ y z : ℝ, 0 ≤ A.eval y + 2 * B.eval y * z + C.eval y * z ^ 2) :
    (∀ y : ℝ, 0 ≤ A.eval y) ∧ (∀ y : ℝ, 0 ≤ C.eval y) ∧
      ∀ y : ℝ, 0 ≤ (A * C - B ^ 2).eval y := by
  refine ⟨fun y ↦ by simpa using hnonneg y 0, biquadratic_C_nonneg hnonneg, fun y ↦ ?_⟩
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
  rcases eq_or_lt_of_le (biquadratic_C_nonneg hnonneg y) with hc0 | hc_pos
  · rw [← hc0, mul_zero, zero_sub]
    have hby : B.eval y = 0 := by
      by_contra hne
      let z : ℝ := -(A.eval y + 1) / (2 * B.eval y)
      have hev := hnonneg y z
      rw [← hc0, zero_mul, add_zero] at hev
      have hcalc : 2 * B.eval y * z = -(A.eval y + 1) := by dsimp [z]; field_simp [hne]
      linarith
    simp [hby]
  · have hev := hnonneg y (-B.eval y / C.eval y)
    have hmul : 0 ≤ C.eval y * (A.eval y + 2 * B.eval y * (-B.eval y / C.eval y) +
        C.eval y * (-B.eval y / C.eval y) ^ 2) := mul_nonneg hc_pos.le hev
    have hid : C.eval y * (A.eval y + 2 * B.eval y * (-B.eval y / C.eval y) +
        C.eval y * (-B.eval y / C.eval y) ^ 2) = A.eval y * C.eval y - B.eval y ^ 2 := by
      field_simp [hc_pos.ne']; ring
    linarith

private lemma natDegree_comp_affine_le {P : Polynomial ℝ} {d : ℕ} (hP : P.natDegree ≤ d)
    (a b : ℝ) : (P.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).natDegree ≤ d := by
  refine Polynomial.natDegree_comp_le.trans ?_
  have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  simpa using Nat.mul_le_mul hP hlin

private lemma isBilinearSOS_root_or_const {A B C : Polynomial ℝ}
    (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 2) (hC : C.natDegree ≤ 2)
    (hnonneg : ∀ y z : ℝ, 0 ≤ A.eval y + 2 * B.eval y * z + C.eval y * z ^ 2)
    (hcase : A.natDegree = 0 ∨ ∃ r : ℝ, A.eval r = 0) :
    IsBilinearSOS A B C := by
  obtain ⟨hA_nn, hC_nn, hD_nn⟩ := biquadratic_nonneg_props hnonneg
  by_cases hA0 : A = 0
  · subst hA0
    have hB0 : B = 0 := Polynomial.funext fun y ↦ by
      have hd := hD_nn y
      simp only [zero_mul, zero_sub, Polynomial.eval_neg, Polynomial.eval_pow,
        Left.nonneg_neg_iff] at hd
      simpa only [Polynomial.eval_zero] using sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))
    subst hB0
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_uni_sq_add_sq_of_eval_nonneg (k := 1) (by omega) hC_nn
    refine ⟨2, fun _ ↦ 0, ![u, v], fun _ ↦ by simp, fun j ↦ ?_, fun y z ↦ ?_⟩
    · fin_cases j <;> simpa using ‹_›
    · rw [Fin.sum_univ_two]
      simp only [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_pow,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · rcases hcase with hdeg0 | ⟨r, hr⟩
    · let a : ℝ := A.coeff 0
      have hA_eq : A = Polynomial.C a := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have ha_pos : 0 < a := lt_of_le_of_ne (by simpa [hA_eq] using hA_nn 0)
        fun h0 ↦ hA0 (by simp [hA_eq, ← h0])
      have hB_deg1 : B.natDegree ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hB2 : B.natDegree = 2 := by omega
        have hB_ne : B ≠ 0 := fun h0 ↦ by simp [h0] at hB2
        have hD_deg : (A * C - B ^ 2).natDegree = 4 := by
          have hAC_le : (A * C).natDegree ≤ 2 := by
            rw [hA_eq]; exact (Polynomial.natDegree_C_mul_le _ _).trans hC
          have hBsq : (B ^ 2).natDegree = 4 := by simp [hB2]
          rw [sub_eq_add_neg]
          exact Polynomial.natDegree_add_eq_right_of_natDegree_lt
            (by rw [Polynomial.natDegree_neg]; omega) |>.trans (by simp [hBsq])
        have hD_lead : (A * C - B ^ 2).leadingCoeff < 0 := by
          have hAC_lt : (A * C).natDegree < 4 := by
            rw [hA_eq]
            exact ((Polynomial.natDegree_C_mul_le _ _).trans hC).trans_lt (by omega)
          rw [Polynomial.leadingCoeff, hD_deg, Polynomial.coeff_sub,
            Polynomial.coeff_eq_zero_of_natDegree_lt hAC_lt, zero_sub]
          have hBsq : (B ^ 2).natDegree = 4 := by simp [hB2]
          rw [← hBsq, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]
          exact neg_lt_zero.mpr (sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB_ne))
        have htend := Polynomial.tendsto_atBot_of_leadingCoeff_nonpos (P := A * C - B ^ 2)
          (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)) hD_lead.le
        obtain ⟨y, hy⟩ := (htend.eventually_lt_atBot 0).exists
        linarith [hD_nn y]
      let R : Polynomial ℝ := C - Polynomial.C (a⁻¹) * B ^ 2
      have hR_deg : R.natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans
        (max_le hC ((Polynomial.natDegree_C_mul_le _ _).trans
          (Polynomial.natDegree_pow_le.trans (by omega))))
      have hR_nn : ∀ y : ℝ, 0 ≤ R.eval y := fun y ↦ by
        dsimp [R]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
        have hd := hD_nn y
        rw [hA_eq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow] at hd
        have hmul := mul_nonneg (inv_nonneg.mpr ha_pos.le) hd
        have hid : a⁻¹ * (a * C.eval y - B.eval y ^ 2) = C.eval y - a⁻¹ * B.eval y ^ 2 := by
          field_simp [ha_pos.ne']
        linarith
      obtain ⟨w₁, w₂, hw₁, hw₂, hR_eq⟩ :=
        exists_uni_sq_add_sq_of_eval_nonneg (k := 1) (by omega) hR_nn
      let sa := Real.sqrt a
      have hsa_ne : sa ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
      have hsa_sq : sa ^ 2 = a := Real.sq_sqrt ha_pos.le
      refine ⟨3, fun j ↦ match j with | 0 => Polynomial.C sa | 1 => 0 | 2 => 0,
        fun j ↦ match j with | 0 => Polynomial.C (sa⁻¹) * B | 1 => w₁ | 2 => w₂,
        fun j ↦ by fin_cases j <;> simp,
        fun j ↦ by
          fin_cases j
          exacts [(Polynomial.natDegree_C_mul_le _ _).trans hB_deg1, hw₁, hw₂],
        fun y z ↦ ?_⟩
      rw [Fin.sum_univ_three]
      have hCy : C.eval y = a⁻¹ * B.eval y ^ 2 + w₁.eval y ^ 2 + w₂.eval y ^ 2 := by
        have := congrArg (Polynomial.eval y) hR_eq
        dsimp [R] at this
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow] at this
        linarith
      simp only [Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_mul, hA_eq, hCy]
      have hinv : sa⁻¹ ^ 2 = a⁻¹ := by rw [inv_pow, hsa_sq]
      calc a + 2 * B.eval y * z + (a⁻¹ * B.eval y ^ 2 + w₁.eval y ^ 2 + w₂.eval y ^ 2) * z ^ 2
          = sa ^ 2 + 2 * (sa * sa⁻¹) * B.eval y * z + sa⁻¹ ^ 2 * B.eval y ^ 2 * z ^ 2 +
              (w₁.eval y * z) ^ 2 + (w₂.eval y * z) ^ 2 := by
            rw [hsa_sq, mul_inv_cancel₀ hsa_ne, hinv]; ring
        _ = (sa + sa⁻¹ * B.eval y * z) ^ 2 + (0 + w₁.eval y * z) ^ 2 +
              (0 + w₂.eval y * z) ^ 2 := by ring
    · obtain ⟨Q₂, hA_fac, hQ₂_deg, hQ₂_nn⟩ :=
        exists_sq_factor_of_eval_nonneg_of_root hA0 hA_nn hr
      have hQ₂_deg0 : Q₂.natDegree = 0 := by omega
      let a : ℝ := Q₂.coeff 0
      have hQ₂_eq : Q₂ = Polynomial.C a := Polynomial.eq_C_of_natDegree_eq_zero hQ₂_deg0
      have ha_pos : 0 < a := lt_of_le_of_ne (by simpa [hQ₂_eq] using hQ₂_nn 0)
        fun h0 ↦ hA0 (by simp [hA_fac, hQ₂_eq, ← h0])
      have hBr : B.IsRoot r := by
        rw [Polynomial.IsRoot.def]
        have hd := hD_nn r
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, hr, zero_mul,
          zero_sub] at hd
        nlinarith [sq_nonneg (B.eval r)]
      obtain ⟨B₁, hB_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hBr
      have hB₁_deg : B₁.natDegree ≤ 1 := by
        by_cases hB₁0 : B₁ = 0
        · simp [hB₁0]
        · have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hB₁0
          rw [← hB_fac, Polynomial.natDegree_X_sub_C] at this
          omega
      let R : Polynomial ℝ := C - Polynomial.C (a⁻¹) * B₁ ^ 2
      have hR_deg : R.natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans
        (max_le hC ((Polynomial.natDegree_C_mul_le _ _).trans
          (Polynomial.natDegree_pow_le.trans (by omega))))
      have hR_nn : ∀ y : ℝ, 0 ≤ R.eval y := fun y ↦ by
        have hne : ∀ t : ℝ, t ≠ r → 0 ≤ R.eval t := fun t htr ↦ by
          have hd := hD_nn t
          rw [hA_fac, hQ₂_eq, hB_fac] at hd
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C] at hd
          have hfactor : ((t - r) ^ 2 * a) * C.eval t - ((t - r) * B₁.eval t) ^ 2 =
              (t - r) ^ 2 * (a * C.eval t - B₁.eval t ^ 2) := by ring
          rw [hfactor] at hd
          have hac : 0 ≤ a * C.eval t - B₁.eval t ^ 2 :=
            nonneg_of_mul_nonneg_right hd (sq_pos_of_ne_zero (sub_ne_zero.mpr htr))
          dsimp [R]
          rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
          have hmul := mul_nonneg (inv_nonneg.mpr ha_pos.le) hac
          have hid : a⁻¹ * (a * C.eval t - B₁.eval t ^ 2) = C.eval t - a⁻¹ * B₁.eval t ^ 2 := by
            field_simp [ha_pos.ne']
          linarith
        rcases eq_or_ne y r with rfl | hyr
        · have ht0 : Filter.Tendsto (fun n : ℕ ↦ y + 1 / ((n : ℝ) + 1)) Filter.atTop
              (nhds (y + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at ht0
          exact ge_of_tendsto (R.continuous.continuousAt.tendsto.comp ht0)
            (Filter.Eventually.of_forall fun n ↦
              hne _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
        · exact hne y hyr
      obtain ⟨w₁, w₂, hw₁, hw₂, hR_eq⟩ :=
        exists_uni_sq_add_sq_of_eval_nonneg (k := 1) (by omega) hR_nn
      let sa := Real.sqrt a
      have hsa_ne : sa ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
      have hsa_sq : sa ^ 2 = a := Real.sq_sqrt ha_pos.le
      refine ⟨3,
        fun j ↦ match j with
          | 0 => Polynomial.C sa * (Polynomial.X - Polynomial.C r) | 1 => 0 | 2 => 0,
        fun j ↦ match j with | 0 => Polynomial.C (sa⁻¹) * B₁ | 1 => w₁ | 2 => w₂,
        fun j ↦ by
          fin_cases j
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_sub_C])
          · simp
          · simp,
        fun j ↦ by
          fin_cases j
          exacts [(Polynomial.natDegree_C_mul_le _ _).trans hB₁_deg, hw₁, hw₂],
        fun y z ↦ ?_⟩
      rw [Fin.sum_univ_three]
      have hCy : C.eval y = a⁻¹ * B₁.eval y ^ 2 + w₁.eval y ^ 2 + w₂.eval y ^ 2 := by
        have := congrArg (Polynomial.eval y) hR_eq
        dsimp [R] at this
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow] at this
        linarith
      have hAy : A.eval y = a * (y - r) ^ 2 := by rw [hA_fac, hQ₂_eq]; simp [mul_comm]
      have hBy : B.eval y = (y - r) * B₁.eval y := by rw [hB_fac]; simp
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_zero, hAy, hBy, hCy]
      have hinv : sa⁻¹ ^ 2 = a⁻¹ := by rw [inv_pow, hsa_sq]
      calc a * (y - r) ^ 2 + 2 * ((y - r) * B₁.eval y) * z +
              (a⁻¹ * B₁.eval y ^ 2 + w₁.eval y ^ 2 + w₂.eval y ^ 2) * z ^ 2
          = sa ^ 2 * (y - r) ^ 2 + 2 * (sa * sa⁻¹) * (y - r) * B₁.eval y * z +
              sa⁻¹ ^ 2 * B₁.eval y ^ 2 * z ^ 2 + (w₁.eval y * z) ^ 2 +
              (w₂.eval y * z) ^ 2 := by
            rw [hsa_sq, mul_inv_cancel₀ hsa_ne, hinv]; ring
        _ = (sa * (y - r) + sa⁻¹ * B₁.eval y * z) ^ 2 + (0 + w₁.eval y * z) ^ 2 +
              (0 + w₂.eval y * z) ^ 2 := by ring

private lemma eq_of_natDegree_le_two (P : Polynomial ℝ) (hP : P.natDegree ≤ 2) :
    P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 := by
  ext m
  rcases m with _ | _ | _ | m
  · simp
  · simp
  · simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree < m + 3 by omega)]; simp

private lemma isBilinearSOS_shift {A B C : Polynomial ℝ} {y₀ z₀ : ℝ}
    (h : IsBilinearSOS
      ((A + 2 * Polynomial.C z₀ * B + Polynomial.C (z₀ ^ 2) * C).comp
        (Polynomial.X + Polynomial.C y₀))
      ((B + Polynomial.C z₀ * C).comp (Polynomial.X + Polynomial.C y₀))
      (C.comp (Polynomial.X + Polynomial.C y₀))) :
    IsBilinearSOS A B C := by
  obtain ⟨k, u, v, hu, hv, hsum⟩ := h
  let sh : Polynomial ℝ := Polynomial.C 1 * Polynomial.X + Polynomial.C (-y₀)
  have hsh_eval : ∀ y : ℝ, sh.eval y = y - y₀ := fun y ↦ by simp [sh, sub_eq_add_neg]
  refine ⟨k,
    fun j ↦ (u j).comp sh - Polynomial.C z₀ * (v j).comp sh,
    fun j ↦ (v j).comp sh,
    fun j ↦ (Polynomial.natDegree_sub_le _ _).trans (max_le
      (natDegree_comp_affine_le (hu j) 1 (-y₀))
      ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_comp_affine_le (hv j) 1 (-y₀)))),
    fun j ↦ natDegree_comp_affine_le (hv j) 1 (-y₀),
    fun y z ↦ ?_⟩
  have hspec := hsum (y - y₀) (z - z₀)
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat, sub_add_cancel] at hspec
  have hlhs : A.eval y + 2 * B.eval y * z + C.eval y * z ^ 2 =
      (A.eval y + 2 * z₀ * B.eval y + z₀ ^ 2 * C.eval y) +
        2 * (B.eval y + z₀ * C.eval y) * (z - z₀) + C.eval y * (z - z₀) ^ 2 := by ring
  rw [hlhs, hspec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    hsh_eval]
  ring

private lemma isBilinearSOS_unit_A_of_no_root {B C' : Polynomial ℝ}
    (hB : B.natDegree ≤ 2) (hC' : C'.natDegree ≤ 2)
    (hD'_pos : ∀ y : ℝ, 0 < ((Polynomial.X ^ 2 + 1) * C' - B ^ 2).eval y)
    (hinf0 : ∀ ε > 0, ∃ y : ℝ, ((Polynomial.X ^ 2 + 1) * C' - B ^ 2).eval y / (y ^ 2 + 1) < ε) :
    IsBilinearSOS (Polynomial.X ^ 2 + 1) B C' := by
  let D' : Polynomial ℝ := (Polynomial.X ^ 2 + 1) * C' - B ^ 2
  have hD'_deg : D'.natDegree ≤ 4 := by
    dsimp [D']
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
      omega
    · exact Polynomial.natDegree_pow_le.trans (by omega)
  have hQ_ne : (Polynomial.X ^ 2 + 1 : Polynomial ℝ) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; norm_num at this
  have hQ_deg : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).degree = 2 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp
  have hlim_zero : Filter.Tendsto
      (fun y : ℝ ↦ D'.eval y / (Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval y)
      Filter.atTop (nhds 0) := by
    by_contra hnot
    have hdeg_ge : (2 : WithBot ℕ) ≤ D'.degree := by
      rw [← hQ_deg]
      exact le_of_not_gt fun hlt ↦ hnot (Polynomial.div_tendsto_atTop_zero_of_degree_lt hlt)
    have hD'_ne : D' ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_ge
    have hlead_pos : 0 < D'.leadingCoeff := by
      by_contra hle
      push Not at hle
      have hlt : D'.leadingCoeff < 0 :=
        lt_of_le_of_ne hle (Polynomial.leadingCoeff_ne_zero.mpr hD'_ne)
      have htend := Polynomial.tendsto_atBot_of_leadingCoeff_nonpos
        (lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < 2) hdeg_ge) hlt.le
      obtain ⟨y, hy⟩ := (htend.eventually_lt_atBot 0).exists
      linarith [hD'_pos y]
    have hQ_lead : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).leadingCoeff = 1 :=
      ((Polynomial.monic_X_pow 2).add_of_left (by simp)).leadingCoeff
    have hpos_infty : ∃ δ > 0, ∃ R > 0, ∀ y : ℝ, R ≤ |y| → δ ≤ D'.eval y / (y ^ 2 + 1) := by
      rcases eq_or_lt_of_le hdeg_ge with hdeg2 | hdeg_gt
      · let L := D'.leadingCoeff / (Polynomial.X ^ 2 + 1 : Polynomial ℝ).leadingCoeff
        have hL_pos : 0 < L := by simp [L, hQ_lead, hlead_pos]
        have hdeg_eq : D'.degree = (Polynomial.X ^ 2 + 1 : Polynomial ℝ).degree :=
          hdeg2.symm.trans hQ_deg.symm
        obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
          ((Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hdeg_eq)
            (Ici_mem_nhds (half_lt_self hL_pos)))
        obtain ⟨R₂, hR₂⟩ := Filter.eventually_atBot.mp
          ((Polynomial.div_tendsto_atBot_leadingCoeff_div_of_degree_eq hdeg_eq)
            (Ici_mem_nhds (half_lt_self hL_pos)))
        refine ⟨L / 2, half_pos hL_pos, max 1 (max R₁ (-R₂)), by positivity, fun y hy ↦ ?_⟩
        have hr1 : R₁ ≤ max 1 (max R₁ (-R₂)) := (le_max_left _ _).trans (le_max_right _ _)
        have hr2 : -R₂ ≤ max 1 (max R₁ (-R₂)) := (le_max_right _ _).trans (le_max_right _ _)
        rcases le_abs.mp hy with hy_pos | hy_neg
        · simpa [L] using hR₁ y (hr1.trans hy_pos)
        · simpa [L] using hR₂ y (by linarith)
      · have hnd_gt : 2 < D'.natDegree := by
          rw [Polynomial.degree_eq_natDegree hD'_ne] at hdeg_gt
          exact WithBot.coe_lt_coe.mp hdeg_gt
        have hD'_even : D'.natDegree = 4 := by
          by_contra hne4
          have hnd3 : D'.natDegree = 3 := by omega
          have ht_bot : Filter.Tendsto (fun y : ℝ ↦ D'.eval y) Filter.atBot Filter.atBot := by
            have hcomp_deg : 0 < (D'.comp (-Polynomial.X)).degree := by
              simp [Polynomial.degree_eq_natDegree hD'_ne, hnd3]
            have hcomp_lead : (D'.comp (-Polynomial.X)).leadingCoeff ≤ 0 := by
              rw [Polynomial.comp_neg_X_leadingCoeff_eq, hnd3]; norm_num; exact hlead_pos.le
            simpa [Function.comp_def] using
              (Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hcomp_deg hcomp_lead).comp
                Filter.tendsto_neg_atBot_atTop
          obtain ⟨y, hy⟩ := (ht_bot.eventually_lt_atBot 0).exists
          linarith [hD'_pos y]
        have ht_top := Polynomial.div_tendsto_atTop_of_degree_gt
          (hQ_deg.trans_lt hdeg_gt) hQ_ne (by simp [hQ_lead, hlead_pos.le])
        have hcomp_gt : ((Polynomial.X ^ 2 + 1 : Polynomial ℝ).comp (-Polynomial.X)).degree <
            (D'.comp (-Polynomial.X)).degree := by
          rw [Polynomial.degree_comp_neg_X, Polynomial.degree_comp_neg_X, hQ_deg]; exact hdeg_gt
        have hQ_nd : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 :=
          Polynomial.natDegree_eq_of_degree_eq_some hQ_deg
        have hcomp_lead : 0 ≤ (D'.comp (-Polynomial.X)).leadingCoeff /
            ((Polynomial.X ^ 2 + 1 : Polynomial ℝ).comp (-Polynomial.X)).leadingCoeff := by
          rw [Polynomial.comp_neg_X_leadingCoeff_eq, Polynomial.comp_neg_X_leadingCoeff_eq,
            hD'_even, hQ_nd]
          norm_num [hQ_lead, hlead_pos.le]
        have hQ_comp_ne : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).comp (-Polynomial.X) ≠ 0 := by
          intro h0; have := congrArg (Polynomial.eval 0) h0; norm_num at this
        have ht_bot' := (Polynomial.div_tendsto_atTop_of_degree_gt hcomp_gt hQ_comp_ne
          hcomp_lead).comp Filter.tendsto_neg_atBot_atTop
        obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (ht_top.eventually_ge_atTop 1)
        obtain ⟨R₂, hR₂⟩ := Filter.eventually_atBot.mp (ht_bot'.eventually_ge_atTop 1)
        refine ⟨1, zero_lt_one, max 1 (max R₁ (-R₂)), by positivity, fun y hy ↦ ?_⟩
        have hr1 : R₁ ≤ max 1 (max R₁ (-R₂)) := (le_max_left _ _).trans (le_max_right _ _)
        have hr2 : -R₂ ≤ max 1 (max R₁ (-R₂)) := (le_max_right _ _).trans (le_max_right _ _)
        rcases le_abs.mp hy with hy_pos | hy_neg
        · simpa using hR₁ y (hr1.trans hy_pos)
        · simpa [Function.comp_def] using hR₂ y (by linarith)
    obtain ⟨δ, hδ_pos, R, hR_pos, htail⟩ := hpos_infty
    let g : ℝ → ℝ := fun y ↦ D'.eval y / (y ^ 2 + 1)
    have hg_cont : Continuous g := D'.continuous.div (by fun_prop) (fun y ↦ by positivity)
    obtain ⟨y_min, -, hy_min⟩ :=
      isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr (by linarith : -R ≤ R)) hg_cont.continuousOn
    have hε_pos : 0 < min δ (g y_min) := lt_min hδ_pos (div_pos (hD'_pos y_min) (by positivity))
    obtain ⟨y, hy⟩ := hinf0 (min δ (g y_min)) hε_pos
    by_cases hyR : |y| ≤ R
    · exact not_lt_of_ge ((min_le_right _ _).trans (hy_min (abs_le.mp hyR))) hy
    · push Not at hyR
      exact not_lt_of_ge ((min_le_left _ _).trans (htail y hyR.le)) hy
  have hdeg_lt : D'.degree < (Polynomial.X ^ 2 + 1 : Polynomial ℝ).degree :=
    (Polynomial.div_tendsto_atTop_zero_iff_degree_lt hQ_ne).mp hlim_zero
  rw [hQ_deg] at hdeg_lt
  have hD'_nd_le1 : D'.natDegree ≤ 1 := by
    by_cases hD0 : D' = 0
    · simp [hD0]
    · rw [Polynomial.degree_eq_natDegree hD0] at hdeg_lt
      have : D'.natDegree < 2 := WithBot.coe_lt_coe.mp hdeg_lt
      omega
  have hD'_nd0 : D'.natDegree = 0 := by
    by_contra hne0
    have hnd1 : D'.natDegree = 1 := by omega
    have hD0 : D' ≠ 0 := fun h0 ↦ by simp [h0] at hnd1
    have h1 : D' = Polynomial.C (D'.coeff 0) + Polynomial.C (D'.coeff 1) * Polynomial.X := by
      ext m
      rcases m with _ | _ | m
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show D'.natDegree < m + 2 by omega)]; simp
    have hc1_ne : D'.coeff 1 ≠ 0 := by
      rw [← hnd1]; exact Polynomial.leadingCoeff_ne_zero.mpr hD0
    let y_bad : ℝ := -(D'.coeff 0 + 1) / D'.coeff 1
    have hev : 0 < D'.eval y_bad := hD'_pos y_bad
    rw [h1] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hev
    have hcalc : D'.coeff 0 + D'.coeff 1 * y_bad = -1 := by
      dsimp [y_bad]; field_simp [hc1_ne]; ring
    linarith
  let d₀ : ℝ := D'.coeff 0
  have hD'_eq_C : D' = Polynomial.C d₀ := Polynomial.eq_C_of_natDegree_eq_zero hD'_nd0
  have hd₀_pos : 0 < d₀ := by
    have h0 : 0 < D'.eval 0 := hD'_pos 0
    rwa [hD'_eq_C, Polynomial.eval_C] at h0
  let b₀ := B.coeff 0; let b₁ := B.coeff 1; let b₂ := B.coeff 2
  let c₀ := C'.coeff 0; let c₁ := C'.coeff 1; let c₂ := C'.coeff 2
  have hB_exp := eq_of_natDegree_le_two B hB
  have hC'_exp := eq_of_natDegree_le_two C' hC'
  have hid_eq :
      Polynomial.C (c₀ - b₀ ^ 2) + Polynomial.C (c₁ - 2 * b₀ * b₁) * Polynomial.X +
        Polynomial.C (c₀ + c₂ - 2 * b₀ * b₂ - b₁ ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (c₁ - 2 * b₁ * b₂) * Polynomial.X ^ 3 +
        Polynomial.C (c₂ - b₂ ^ 2) * Polynomial.X ^ 4 = Polynomial.C d₀ := by
    calc _ = (Polynomial.X ^ 2 + 1) *
              (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
                Polynomial.C c₂ * Polynomial.X ^ 2) -
            (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X +
              Polynomial.C b₂ * Polynomial.X ^ 2) ^ 2 := by
            simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
      _ = (Polynomial.X ^ 2 + 1) * C' - B ^ 2 := by rw [← hC'_exp, ← hB_exp]
      _ = Polynomial.C d₀ := hD'_eq_C
  have hcoeff_eq : ∀ n : ℕ, (Polynomial.C (c₀ - b₀ ^ 2) +
      Polynomial.C (c₁ - 2 * b₀ * b₁) * Polynomial.X +
      Polynomial.C (c₀ + c₂ - 2 * b₀ * b₂ - b₁ ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (c₁ - 2 * b₁ * b₂) * Polynomial.X ^ 3 +
      Polynomial.C (c₂ - b₂ ^ 2) * Polynomial.X ^ 4).coeff n = (Polynomial.C d₀).coeff n :=
    fun n ↦ congrArg (fun p : Polynomial ℝ ↦ p.coeff n) hid_eq
  have h0_eq : c₀ - b₀ ^ 2 = d₀ := by
    have h := hcoeff_eq 0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; exact h
  have h1_eq : c₁ - 2 * b₀ * b₁ = 0 := by
    have h := hcoeff_eq 1
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; exact h
  have h2_eq : c₀ + c₂ - 2 * b₀ * b₂ - b₁ ^ 2 = 0 := by
    have h := hcoeff_eq 2
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; exact h
  have h3_eq : c₁ - 2 * b₁ * b₂ = 0 := by
    have h := hcoeff_eq 3
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; exact h
  have hc4 : c₂ - b₂ ^ 2 = 0 := by
    have h := hcoeff_eq 4
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; exact h
  have hb0_eq_b2 : b₀ = b₂ := by
    rcases mul_eq_zero.mp (by linarith : 2 * b₁ * (b₂ - b₀) = 0) with h2b1 | hsub
    · have hb1_0 : b₁ = 0 := by linarith
      have hd0_neg : d₀ = -(b₂ - b₀) ^ 2 := by nlinarith
      linarith [sq_nonneg (b₂ - b₀)]
    · linarith
  have hc2_val : c₂ = b₂ ^ 2 := by linarith
  have hc1_val : c₁ = 2 * b₁ * b₂ := by linarith
  have hc0_val : c₀ = b₁ ^ 2 + b₂ ^ 2 := by rw [hb0_eq_b2, hc2_val] at h2_eq; nlinarith
  refine ⟨2, ![Polynomial.X, 1],
    ![Polynomial.C b₂ * Polynomial.X + Polynomial.C b₁, Polynomial.C b₂],
    fun j ↦ by fin_cases j <;> simp,
    fun j ↦ by
      fin_cases j
      · exact (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      · simp,
    fun y z ↦ ?_⟩
  rw [Fin.sum_univ_two]
  have hBy : B.eval y = b₀ + b₁ * y + b₂ * y ^ 2 := by conv_lhs => rw [hB_exp]; simp [b₀, b₁, b₂]
  have hC'y : C'.eval y = c₀ + c₁ * y + c₂ * y ^ 2 := by
    conv_lhs => rw [hC'_exp]; simp [c₀, c₁, c₂]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    hBy, hC'y, hb0_eq_b2, hc0_val, hc1_val, hc2_val]
  ring

private lemma isBilinearSOS_unit_A {B C : Polynomial ℝ}
    (hB : B.natDegree ≤ 2) (hC : C.natDegree ≤ 2)
    (hnonneg : ∀ y z : ℝ, 0 ≤ (y ^ 2 + 1) + 2 * B.eval y * z + C.eval y * z ^ 2) :
    IsBilinearSOS (Polynomial.X ^ 2 + 1) B C := by
  have hnonneg' : ∀ y z : ℝ,
      0 ≤ (Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval y + 2 * B.eval y * z + C.eval y * z ^ 2 :=
    fun y z ↦ by simpa using hnonneg y z
  obtain ⟨-, -, hD_nn⟩ := biquadratic_nonneg_props hnonneg'
  let f : ℝ → ℝ := fun y ↦ C.eval y - B.eval y ^ 2 / (y ^ 2 + 1)
  have hf_nn : ∀ y : ℝ, 0 ≤ f y := fun y ↦ by
    dsimp [f]
    have hd := hD_nn y
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hd
    have hy1 : 0 < y ^ 2 + 1 := by positivity
    have hdiv := div_nonneg hd hy1.le
    have hid : ((y ^ 2 + 1) * C.eval y - B.eval y ^ 2) / (y ^ 2 + 1) =
        C.eval y - B.eval y ^ 2 / (y ^ 2 + 1) := by field_simp [hy1.ne']
    linarith
  let S : Set ℝ := Set.range f
  have hS_ne : S.Nonempty := ⟨f 0, 0, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨y, rfl⟩; exact hf_nn y⟩
  let μ : ℝ := sInf S
  have hμ_nn : 0 ≤ μ := le_csInf hS_ne (by rintro _ ⟨y, rfl⟩; exact hf_nn y)
  have hμ_le : ∀ y : ℝ, μ ≤ f y := fun y ↦ csInf_le hS_bdd ⟨y, rfl⟩
  let C' : Polynomial ℝ := C - Polynomial.C μ
  have hC'_deg : C'.natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hC (by simp))
  have hD'_nn : ∀ y : ℝ, 0 ≤ ((Polynomial.X ^ 2 + 1) * C' - B ^ 2).eval y := fun y ↦ by
    have hle := hμ_le y
    dsimp [f] at hle
    have hy1 : 0 < y ^ 2 + 1 := by positivity
    have hmul := mul_nonneg hy1.le (by linarith : 0 ≤ C.eval y - μ - B.eval y ^ 2 / (y ^ 2 + 1))
    have hid : (y ^ 2 + 1) * (C.eval y - μ - B.eval y ^ 2 / (y ^ 2 + 1)) =
        (y ^ 2 + 1) * (C.eval y - μ) - B.eval y ^ 2 := by field_simp [hy1.ne']
    rw [hid] at hmul
    simpa [C', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow] using hmul
  have hp'_nn : ∀ y z : ℝ, 0 ≤ (y ^ 2 + 1) + 2 * B.eval y * z + C'.eval y * z ^ 2 := fun y z ↦ by
    have hy1 : 0 < y ^ 2 + 1 := by positivity
    have hd := hD'_nn y
    simp only [C', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] at hd ⊢
    have hmul : 0 ≤ (y ^ 2 + 1 + B.eval y * z) ^ 2 +
        ((y ^ 2 + 1) * (C.eval y - μ) - B.eval y ^ 2) * z ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg z))
    have hid : (y ^ 2 + 1 + B.eval y * z) ^ 2 +
        ((y ^ 2 + 1) * (C.eval y - μ) - B.eval y ^ 2) * z ^ 2 =
        (y ^ 2 + 1) * (y ^ 2 + 1 + 2 * B.eval y * z + (C.eval y - μ) * z ^ 2) := by ring
    rw [hid] at hmul
    exact nonneg_of_mul_nonneg_right hmul hy1
  suffices hC' : IsBilinearSOS (Polynomial.X ^ 2 + 1) B C' by
    obtain ⟨k, u, v, hu, hv, hsum⟩ := hC'
    refine ⟨k + 1, Fin.snoc u 0, Fin.snoc v (Polynomial.C (Real.sqrt μ)),
      fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simpa using hu i) j,
      fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simpa using hv i) j,
      fun y z ↦ ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Polynomial.eval_zero, Polynomial.eval_C, zero_add,
      mul_pow, Real.sq_sqrt hμ_nn]
    have hspec := hsum y z
    simp only [C', Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_C] at hspec ⊢
    linarith
  let D' : Polynomial ℝ := (Polynomial.X ^ 2 + 1) * C' - B ^ 2
  by_cases hroot : ∃ y₀ : ℝ, D'.eval y₀ = 0
  · obtain ⟨y₀, hy₀⟩ := hroot
    have hd0 : (y₀ ^ 2 + 1) * C'.eval y₀ = B.eval y₀ ^ 2 := by
      have := hy₀
      simp only [D', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at this
      linarith
    by_cases hCy0 : C'.eval y₀ = 0
    · have hswap : IsBilinearSOS C' B (Polynomial.X ^ 2 + 1) :=
        isBilinearSOS_root_or_const hC'_deg hB
          ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
          (fun y z ↦ by
            by_cases hz : z = 0
            · subst hz
              have hle := hμ_le y
              dsimp [f] at hle
              have hb2 : 0 ≤ B.eval y ^ 2 / (y ^ 2 + 1) := by positivity
              simp only [C', Polynomial.eval_sub, Polynomial.eval_C, sq, mul_zero, add_zero]
              linarith
            · have hmul := mul_nonneg (sq_nonneg z) (hp'_nn y z⁻¹)
              have hid : z ^ 2 * ((y ^ 2 + 1) + 2 * B.eval y * z⁻¹ + C'.eval y * (z⁻¹) ^ 2) =
                  C'.eval y + 2 * B.eval y * z + (y ^ 2 + 1) * z ^ 2 := by field_simp [hz]; ring
              rw [hid] at hmul; simpa using hmul)
          (Or.inr ⟨y₀, hCy0⟩)
      obtain ⟨k, u, v, hu, hv, hsum⟩ := hswap
      refine ⟨k, v, u, hv, hu, fun y z ↦ ?_⟩
      have hne : ∀ t : ℝ, t ≠ 0 →
          (y ^ 2 + 1) + 2 * B.eval y * t + C'.eval y * t ^ 2 =
            ∑ j : Fin k, ((v j).eval y + (u j).eval y * t) ^ 2 := fun t ht ↦ by
        have hs := hsum y t⁻¹
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hs
        calc (y ^ 2 + 1) + 2 * B.eval y * t + C'.eval y * t ^ 2
            = t ^ 2 * (C'.eval y + 2 * B.eval y * t⁻¹ + (y ^ 2 + 1) * (t⁻¹) ^ 2) := by
              field_simp [ht]; ring
          _ = t ^ 2 * ∑ j : Fin k, ((u j).eval y + (v j).eval y * t⁻¹) ^ 2 := by rw [hs]
          _ = ∑ j : Fin k, ((v j).eval y + (u j).eval y * t) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by field_simp [ht]; ring
      by_cases hz : z = 0
      · subst hz
        have ht0 : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hl : Filter.Tendsto
            (fun t : ℝ ↦ (y ^ 2 + 1) + 2 * B.eval y * t + C'.eval y * t ^ 2)
            (nhds 0) (nhds ((y ^ 2 + 1) + 2 * B.eval y * 0 + C'.eval y * 0 ^ 2)) :=
          Continuous.continuousAt (by fun_prop)
        have hr : Filter.Tendsto
            (fun t : ℝ ↦ ∑ j : Fin k, ((v j).eval y + (u j).eval y * t) ^ 2)
            (nhds 0) (nhds (∑ j : Fin k, ((v j).eval y + (u j).eval y * 0) ^ 2)) :=
          Continuous.continuousAt (by fun_prop)
        simpa using tendsto_nhds_unique (hl.comp ht0)
          ((hr.comp ht0).congr' (Filter.Eventually.of_forall fun n ↦
            (hne _ (by positivity)).symm))
      · simpa using hne z hz
    · let z₀ : ℝ := -B.eval y₀ / C'.eval y₀
      let shY : Polynomial ℝ := Polynomial.C 1 * Polynomial.X + Polynomial.C y₀
      have hshY_eq : shY = Polynomial.X + Polynomial.C y₀ := by simp [shY]
      let Aq : Polynomial ℝ := ((Polynomial.X ^ 2 + 1 : Polynomial ℝ) +
          2 * Polynomial.C z₀ * B + Polynomial.C (z₀ ^ 2) * C').comp
            (Polynomial.X + Polynomial.C y₀)
      let Bq : Polynomial ℝ := (B + Polynomial.C z₀ * C').comp (Polynomial.X + Polynomial.C y₀)
      let Cq : Polynomial ℝ := C'.comp (Polynomial.X + Polynomial.C y₀)
      have hAq_deg : Aq.natDegree ≤ 2 := by
        rw [show Aq = ((Polynomial.X ^ 2 + 1 : Polynomial ℝ) +
            2 * Polynomial.C z₀ * B + Polynomial.C (z₀ ^ 2) * C').comp shY by rw [hshY_eq]]
        refine natDegree_comp_affine_le ?_ 1 y₀
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
          · rw [show (2 : Polynomial ℝ) * Polynomial.C z₀ * B = Polynomial.C (2 * z₀) * B by
              rw [map_mul, map_ofNat]]
            exact (Polynomial.natDegree_C_mul_le _ _).trans hB
        · exact (Polynomial.natDegree_C_mul_le _ _).trans hC'_deg
      have hBq_deg : Bq.natDegree ≤ 2 := by
        rw [show Bq = (B + Polynomial.C z₀ * C').comp shY by rw [hshY_eq]]
        exact natDegree_comp_affine_le ((Polynomial.natDegree_add_le _ _).trans
          (max_le hB ((Polynomial.natDegree_C_mul_le _ _).trans hC'_deg))) 1 y₀
      have hCq_deg : Cq.natDegree ≤ 2 := by
        rw [show Cq = C'.comp shY by rw [hshY_eq]]
        exact natDegree_comp_affine_le hC'_deg 1 y₀
      have hq_nn : ∀ y z : ℝ, 0 ≤ Aq.eval y + 2 * Bq.eval y * z + Cq.eval y * z ^ 2 :=
        fun y z ↦ by
        have hval := hp'_nn (y + y₀) (z + z₀)
        have hid : Aq.eval y + 2 * Bq.eval y * z + Cq.eval y * z ^ 2 =
            ((y + y₀) ^ 2 + 1) + 2 * B.eval (y + y₀) * (z + z₀) +
              C'.eval (y + y₀) * (z + z₀) ^ 2 := by
          simp only [Aq, Bq, Cq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
            Polynomial.eval_ofNat]
          ring
        linarith
      have hAq0 : Aq.eval 0 = 0 := by
        simp only [Aq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
          Polynomial.eval_ofNat, zero_add]
        dsimp [z₀]
        have hcalc : C'.eval y₀ * ((y₀ ^ 2 + 1) +
            2 * (-B.eval y₀ / C'.eval y₀) * B.eval y₀ +
            (-B.eval y₀ / C'.eval y₀) ^ 2 * C'.eval y₀) =
            (y₀ ^ 2 + 1) * C'.eval y₀ - B.eval y₀ ^ 2 := by field_simp [hCy0]; ring
        have h0_mul : C'.eval y₀ * ((y₀ ^ 2 + 1) +
            2 * (-B.eval y₀ / C'.eval y₀) * B.eval y₀ +
            (-B.eval y₀ / C'.eval y₀) ^ 2 * C'.eval y₀) = 0 := by rw [hcalc, hd0, sub_self]
        exact (mul_eq_zero.mp h0_mul).resolve_left hCy0
      exact isBilinearSOS_shift
        (isBilinearSOS_root_or_const hAq_deg hBq_deg hCq_deg hq_nn (Or.inr ⟨0, hAq0⟩))
  · push Not at hroot
    refine isBilinearSOS_unit_A_of_no_root hB hC'_deg
      (fun y ↦ lt_of_le_of_ne (hD'_nn y) (hroot y).symm) fun ε hε ↦ ?_
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hS_ne (show μ < μ + ε by linarith)
    refine ⟨y, ?_⟩
    have hy1 : y ^ 2 + 1 ≠ 0 := by positivity
    have hgy : ((Polynomial.X ^ 2 + 1) * C' - B ^ 2).eval y / (y ^ 2 + 1) = f y - μ := by
      dsimp [f, C']
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
      field_simp [hy1]; ring
    linarith

/-- **Biquadratic `(2, 2)` Sum-of-Squares Theorem**: every real biquadratic polynomial
`A(y) + 2 B(y) z + C(y) z^2` (`A, B, C : Polynomial ℝ` with `natDegree ≤ 2`) that is everywhere
nonnegative on `ℝ × ℝ` admits a bilinear sum-of-squares representation `IsBilinearSOS A B C` as a
finite sum of squares `(u_j(y) + v_j(y) z)^2` with `natDegree (u_j), natDegree (v_j) ≤ 1`. -/
theorem isBilinearSOS_of_eval_nonneg {A B C : Polynomial ℝ}
    (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 2) (hC : C.natDegree ≤ 2)
    (hnonneg : ∀ y z : ℝ, 0 ≤ A.eval y + 2 * B.eval y * z + C.eval y * z ^ 2) :
    IsBilinearSOS A B C := by
  obtain ⟨hA_nn, -, -⟩ := biquadratic_nonneg_props hnonneg
  by_cases hcase : A.natDegree = 0 ∨ ∃ r : ℝ, A.eval r = 0
  · exact isBilinearSOS_root_or_const hA hB hC hnonneg hcase
  · push Not at hcase
    rcases hcase with ⟨hdeg_ne0, hno_root⟩
    have hA_ne0 : A ≠ 0 := fun h0 ↦ hdeg_ne0 (by simp [h0])
    let A_c : Polynomial ℂ := A.map (algebraMap ℝ ℂ)
    have hAc_deg : 0 < A_c.degree := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
        Polynomial.degree_eq_natDegree hA_ne0]
      exact_mod_cast Nat.pos_of_ne_zero hdeg_ne0
    obtain ⟨w, hw⟩ := Complex.exists_root hAc_deg
    have hwim : w.im ≠ 0 := by
      intro him0
      have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him0
      have hroot_re : A.eval w.re = 0 := by
        have hc : A_c.eval (w.re : ℂ) = 0 := by rwa [Polynomial.IsRoot.def, hw_eq] at hw
        rw [show (w.re : ℂ) = algebraMap ℝ ℂ w.re from rfl,
          Polynomial.eval_map, Polynomial.eval₂_hom] at hc
        exact (algebraMap ℝ ℂ).injective (hc.trans (map_zero _).symm)
      exact hno_root w.re hroot_re
    have hAw : Polynomial.aeval w A = 0 := by rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
    obtain ⟨Q, hA_fac, hQ_deg, hQ_nn⟩ :=
      exists_quad_factor_of_eval_nonneg_of_complex_root hA_ne0 hA_nn hAw hwim
    have hQ_deg0 : Q.natDegree = 0 := by omega
    let a : ℝ := Q.coeff 0
    have hQ_eq : Q = Polynomial.C a := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0
    have ha_pos : 0 < a := lt_of_le_of_ne (by simpa [hQ_eq] using hQ_nn 0)
      fun h0 ↦ hA_ne0 (by simp [hA_fac, hQ_eq, ← h0])
    let r : ℝ := w.re; let s : ℝ := |w.im|
    have hs_pos : 0 < s := abs_pos.mpr hwim
    have hs_sq : s ^ 2 = w.im ^ 2 := sq_abs w.im
    have hA_form : ∀ y : ℝ, A.eval y = a * ((y - r) ^ 2 + s ^ 2) := fun y ↦ by
      rw [hA_fac, hQ_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← hs_sq, r]
      ring
    let φ : Polynomial ℝ := Polynomial.C s * Polynomial.X + Polynomial.C r
    let scale : ℝ := (a * s ^ 2)⁻¹
    have hscale_pos : 0 < scale := by dsimp [scale]; positivity
    let B₁ : Polynomial ℝ := Polynomial.C scale * B.comp φ
    let C₁ : Polynomial ℝ := Polynomial.C scale * C.comp φ
    have hB₁_deg : B₁.natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_comp_affine_le hB s r)
    have hC₁_deg : C₁.natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_comp_affine_le hC s r)
    have h1_nn : ∀ y z : ℝ, 0 ≤ (y ^ 2 + 1) + 2 * B₁.eval y * z + C₁.eval y * z ^ 2 := fun y z ↦ by
      have hev := hnonneg (s * y + r) z
      rw [hA_form] at hev
      have hmul := mul_nonneg hscale_pos.le hev
      have hid : scale * (a * ((s * y + r - r) ^ 2 + s ^ 2) +
            2 * B.eval (s * y + r) * z + C.eval (s * y + r) * z ^ 2) =
          (y ^ 2 + 1) + 2 * (scale * B.eval (s * y + r)) * z +
            (scale * C.eval (s * y + r)) * z ^ 2 := by
        dsimp [scale]
        have ha_ne : a ≠ 0 := ha_pos.ne'
        have hs_ne : s ≠ 0 := hs_pos.ne'
        field_simp [ha_ne, hs_ne]; ring
      rw [hid] at hmul
      simpa [B₁, C₁, φ] using hmul
    obtain ⟨k, u, v, hu, hv, hsum⟩ := isBilinearSOS_unit_A hB₁_deg hC₁_deg h1_nn
    let ψ : Polynomial ℝ := Polynomial.C (s⁻¹) * Polynomial.X + Polynomial.C (-r * s⁻¹)
    let c_sqrt : ℝ := Real.sqrt (a * s ^ 2)
    have hc_sq : c_sqrt ^ 2 = a * s ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨k,
      fun j ↦ Polynomial.C c_sqrt * (u j).comp ψ,
      fun j ↦ Polynomial.C c_sqrt * (v j).comp ψ,
      fun j ↦ (Polynomial.natDegree_C_mul_le _ _).trans
        (natDegree_comp_affine_le (hu j) (s⁻¹) (-r * s⁻¹)),
      fun j ↦ (Polynomial.natDegree_C_mul_le _ _).trans
        (natDegree_comp_affine_le (hv j) (s⁻¹) (-r * s⁻¹)),
      fun y z ↦ ?_⟩
    have hy_inv : ψ.eval y = (y - r) / s := by simp [ψ]; ring
    have hφ_ψ : s * ((y - r) / s) + r = y := by field_simp [hs_pos.ne']; ring
    have hspec := hsum ((y - r) / s) z
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hspec
    have hlhs : A.eval y + 2 * B.eval y * z + C.eval y * z ^ 2 =
        a * s ^ 2 * ((((y - r) / s) ^ 2 + 1) +
          2 * B₁.eval ((y - r) / s) * z + C₁.eval ((y - r) / s) * z ^ 2) := by
      rw [hA_form]
      simp only [B₁, C₁, φ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, hφ_ψ]
      dsimp [scale]
      have ha_ne : a ≠ 0 := ha_pos.ne'
      have hs_ne : s ≠ 0 := hs_pos.ne'
      field_simp [ha_ne, hs_ne]
    rw [hlhs, hspec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hy_inv, ← hc_sq]
    ring

end Biquadratic

end Optimization.SumOfSquares
