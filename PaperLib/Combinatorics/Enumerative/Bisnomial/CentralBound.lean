module

public import PaperLib.Combinatorics.Enumerative.Bisnomial.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shifted Vandermonde--Chu Convolution and Central Bisnomial Bounds

Convolution identities, central-column maximality, row-sum pigeonhole upper bounds, and uniform
$O((s + 1)^{n - 1} / \sqrt{n})$ Fourier upper bounds for homogeneous bisnomial coefficients
$\binom{n}{k}_s = [X^k](1 + X + \dots + X^s)^n$.

## Main declarations

- **Shifted Vandermonde--Chu convolution and central maximality**:
  `PaperLib.Combinatorics.bisnomial_add_eq_sum`,
  `PaperLib.Combinatorics.bisnomial_mul_sub_central`,
  `PaperLib.Combinatorics.sum_bisnomial_sq`,
  `PaperLib.Combinatorics.sum_bisnomial_mul_le_sum_sq`,
  `PaperLib.Combinatorics.sum_bisnomial_mul_eq_sum_sq_iff`.
- **Row-sum pigeonhole upper bound**: `PaperLib.Combinatorics.bisnomial_le_pow_pred`.
- **Uniform Fourier upper bound**: `PaperLib.Combinatorics.bisnomial_mul_sqrt_le`,
  `PaperLib.Combinatorics.bisnomial_le_five_mul_pow_div_sqrt`.

## References

- J. E. Freund, *Restricted Occupancy Theory—A Generalization of Pascal's Triangle*, Amer. Math.
  Monthly **63** (1956), no. 1, 20–27, doi:10.1080/00029890.1956.11988751.
- R. P. Stanley, *Log-Concave and Unimodal Sequences in Algebra, Combinatorics, and Geometry*,
  Ann. New York Acad. Sci. **576** (1989), 500–535, doi:10.1111/j.1749-6632.1989.tb16434.x.
- L. Comtet, *Advanced Combinatorics*, D. Reidel, Dordrecht, 1974, doi:10.1007/978-94-010-2196-8.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge Univ. Press, 1997,
  doi:10.1017/cbo9780511805967.
-/

public section

open scoped Finset Polynomial

namespace PaperLib.Combinatorics

/-! ### 1. Shifted Vandermonde--Chu Convolution and Central Maximality -/

section ShiftedConvolution

/-- Shifted Vandermonde--Chu convolution for homogeneous bisnomial coefficients:
$\binom{n_1 + n_2}{k}_s = \sum_{r = 0}^{k} \binom{n_1}{r}_s \binom{n_2}{k - r}_s$. -/
theorem bisnomial_add_eq_sum (n₁ n₂ k s : ℕ) :
    bisnomial (n₁ + n₂) k s =
      ∑ r ∈ Finset.range (k + 1), bisnomial n₁ r s * bisnomial n₂ (k - r) s := by
  rw [bisnomial_eq_coeff, pow_add, Polynomial.coeff_mul]
  refine (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r t ↦
    ((∑ j ∈ Finset.range (s + 1), (Polynomial.X : Polynomial ℕ) ^ j) ^ n₁).coeff r *
      ((∑ j ∈ Finset.range (s + 1), (Polynomial.X : Polynomial ℕ) ^ j) ^ n₂).coeff t) k).trans ?_
  exact Finset.sum_congr rfl fun r _ ↦ by rw [bisnomial_eq_coeff, bisnomial_eq_coeff]

/-- Shifted central product identity: for `j ≤ n`,
$\binom{2n}{(n - j)s}_s = \sum_{k = 0}^{(n - j)s} \binom{n + j}{k}_s \binom{n - j}{k}_s$. -/
theorem bisnomial_mul_sub_central {n j : ℕ} (hj : j ≤ n) (s : ℕ) :
    bisnomial (2 * n) ((n - j) * s) s =
      ∑ k ∈ Finset.range ((n - j) * s + 1),
        bisnomial (n + j) k s * bisnomial (n - j) k s := by
  have hsum : (n + j) + (n - j) = 2 * n := by omega
  rw [← hsum, bisnomial_add_eq_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ (n - j) * s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [bisnomial_symm hk_le]

/-- Central row-square identity:
$\sum_{k = 0}^{n s} \binom{n}{k}_s^2 = \binom{2n}{n s}_s$. -/
theorem sum_bisnomial_sq (n s : ℕ) :
    ∑ k ∈ Finset.range (n * s + 1), bisnomial n k s ^ 2 = bisnomial (2 * n) (n * s) s := by
  have h := bisnomial_mul_sub_central (Nat.zero_le n) s
  simpa only [Nat.sub_zero, add_zero, sq] using h.symm

/-- Off-diagonal inner-product bound: for `j ≤ n`,
$\sum_{k = 0}^{(n - j)s} \binom{n + j}{k}_s \binom{n - j}{k}_s
\le \sum_{k = 0}^{n s} \binom{n}{k}_s^2$. -/
theorem sum_bisnomial_mul_le_sum_sq {n j : ℕ} (hj : j ≤ n) (s : ℕ) :
    ∑ k ∈ Finset.range ((n - j) * s + 1), bisnomial (n + j) k s * bisnomial (n - j) k s ≤
      ∑ k ∈ Finset.range (n * s + 1), bisnomial n k s ^ 2 := by
  rw [← bisnomial_mul_sub_central hj s, sum_bisnomial_sq]
  have hdiv : (2 * n * s + 1) / 2 = n * s := by
    rw [mul_assoc, Nat.mul_add_div (by decide : 0 < 2)]
    simp
  rw [← hdiv]
  exact bisnomial_le_mid (2 * n) ((n - j) * s) s

/-- Strict off-diagonal drop: for `1 ≤ n`, `1 ≤ s`, and `j ≤ n`, the shifted product sum equals
the central row-square sum if and only if `j = 0`. -/
theorem sum_bisnomial_mul_eq_sum_sq_iff {n j s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hj : j ≤ n) :
    (∑ k ∈ Finset.range ((n - j) * s + 1), bisnomial (n + j) k s * bisnomial (n - j) k s =
      ∑ k ∈ Finset.range (n * s + 1), bisnomial n k s ^ 2) ↔ j = 0 := by
  rw [← bisnomial_mul_sub_central hj s, sum_bisnomial_sq]
  have heven : Even ((2 * n) * s) := ⟨n * s, by ring⟩
  have hmax := bisnomial_eq_max_iff_of_even (n := 2 * n) (s := s) (by omega) hs heven
    ((n - j) * s)
  have hdiv : (2 * n) * s / 2 = n * s := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hdiv] at hmax
  rw [hmax]
  constructor
  · intro heq
    have hsub : n - j = n := Nat.eq_of_mul_eq_mul_right hs heq
    omega
  · rintro rfl
    simp

end ShiftedConvolution

/-! ### 2. Row-Sum Pigeonhole Upper Bound -/

section RowPigeonhole

/-- Row-sum pigeonhole upper bound: for `1 ≤ n` and all `k, s : ℕ`,
$\binom{n}{k}_s \le (s + 1)^{n - 1}$. -/
theorem bisnomial_le_pow_pred {n : ℕ} (hn : 1 ≤ n) (k s : ℕ) :
    bisnomial n k s ≤ (s + 1) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, bisnomial_succ]
  let S : Finset ℕ := (Finset.range (s + 1)).filter (fun j ↦ j ≤ k ∧ k - j ≤ m * s)
  have hfilt :
      ∑ j ∈ Finset.range (s + 1), (if j ≤ k then bisnomial m (k - j) s else 0) =
        ∑ j ∈ S, bisnomial m (k - j) s := by
    have h_on_S :
        ∑ j ∈ S, bisnomial m (k - j) s =
          ∑ j ∈ S, (if j ≤ k then bisnomial m (k - j) s else 0) :=
      Finset.sum_congr rfl fun j hj ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hj).2.1 h).symm
    rw [h_on_S]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    simp only [S, Finset.mem_filter, not_and, not_le] at hnot
    split_ifs with hjk
    · exact bisnomial_eq_zero_of_lt (hnot hj hjk)
    · rfl
  rw [hfilt, ← sum_bisnomial m s]
  refine Finset.sum_le_sum_of_injOn (fun j ↦ k - j) ?_ ?_
    (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ Nat.zero_le _)
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
    dsimp only at heq
    have := hj₁.2.1
    have := hj₂.2.1
    omega
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    simp only [S, Finset.mem_filter] at hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2.2)

end RowPigeonhole

/-! ### 3. Uniform Fourier Upper Bound -/

section FourierBound

private noncomputable def dirichletPoly (q : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Finset.range q, Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)

private lemma dirichletPoly_continuous (q : ℕ) : Continuous (dirichletPoly q) := by
  unfold dirichletPoly
  fun_prop

private lemma norm_dirichletPoly_neg (q : ℕ) (θ : ℝ) :
    ‖dirichletPoly q (-θ)‖ = ‖dirichletPoly q θ‖ := by
  have hconj : dirichletPoly q (-θ) = starRingEnd ℂ (dirichletPoly q θ) := by
    simp only [dirichletPoly, map_sum, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp [mul_assoc]
  simp [hconj]

private lemma norm_sin_mul_dirichletPoly (q : ℕ) (θ : ℝ) :
    |Real.sin (θ / 2)| * ‖dirichletPoly q θ‖ = |Real.sin ((q : ℝ) * (θ / 2))| := by
  let w : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ / 2)
  have hw2 : w ^ 2 = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hw_inv : w⁻¹ = Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) :=
    (Complex.exp_neg _).symm
  have hdiff : ∀ y : ℝ,
      Complex.exp ((y : ℂ) * Complex.I) - Complex.exp (-((y : ℂ) * Complex.I)) =
        2 * (Real.sin y : ℂ) * Complex.I := by
    intro y
    have hneg : -((y : ℂ) * Complex.I) = ((-y : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hgeom : (w ^ 2 - 1) * dirichletPoly q θ = w ^ (2 * q) - 1 := by
    have hpoly : dirichletPoly q θ = ∑ j ∈ Finset.range q, (w ^ 2) ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw2, ← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hpoly, mul_comm, geom_sum_mul, ← pow_mul]
  have hid : w * (w - w⁻¹) * dirichletPoly q θ = w ^ q * (w ^ q - (w ^ q)⁻¹) := by
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have h1 : w * (w - w⁻¹) = w ^ 2 - 1 := by
      rw [mul_sub, sq, mul_inv_cancel₀ hw_ne]
    have h2 : w ^ q * (w ^ q - (w ^ q)⁻¹) = w ^ (2 * q) - 1 := by
      rw [mul_sub, ← pow_add, two_mul, mul_inv_cancel₀ (pow_ne_zero q hw_ne)]
    rw [h1, h2, hgeom]
  have hnorm := congrArg norm hid
  simp only [norm_mul, norm_pow, hw_norm, one_pow, one_mul] at hnorm
  have hsub1 : ‖w - w⁻¹‖ = 2 * |Real.sin (θ / 2)| := by
    rw [hw_inv, hdiff (θ / 2), norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hwq : w ^ q = Complex.exp ((((q : ℝ) * (θ / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsubq : ‖w ^ q - (w ^ q)⁻¹‖ = 2 * |Real.sin ((q : ℝ) * (θ / 2))| := by
    rw [hwq, ← Complex.exp_neg, hdiff ((q : ℝ) * (θ / 2)), norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [hsub1, hsubq] at hnorm
  linarith

private lemma integral_cexp_int_mul_I (d : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I) =
      if d = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hd
  · subst hd
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    push_cast
    ring
  · let c : ℂ := (d : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hd) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ Complex.exp (c * (θ : ℂ)) / c
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) θ :=
        (Complex.ofRealCLM.hasDerivAt).const_mul c
      have h2 := h1.cexp.div_const c
      convert h2 using 1
      rw [mul_one, mul_div_cancel_right₀ _ hc]
      congr 1
      simp only [c]
      ring
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I))
        MeasureTheory.volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have harg : c * (Real.pi : ℂ) =
          c * ((-Real.pi : ℝ) : ℂ) + (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [c, Complex.ofReal_neg]
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hper]

private lemma fourier_coeff_bisnomial (n k s : ℕ) :
    (bisnomial n k s : ℂ) * (2 * Real.pi : ℂ) =
      ∫ θ in (-Real.pi)..Real.pi,
        dirichletPoly (s + 1) θ ^ n * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
  let P : Polynomial ℕ := ∑ j ∈ Finset.range (s + 1), Polynomial.X ^ j
  let M : ℕ := max (k + 1) ((P ^ n).natDegree + 1)
  have hkM : k ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  have hdegM : (P ^ n).natDegree < M := by omega
  have hpoly_eq : ∀ θ : ℝ,
      dirichletPoly (s + 1) θ ^ n =
        ∑ m ∈ Finset.range M,
          (bisnomial n m s : ℂ) * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := by
    intro θ
    let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have haeval : Polynomial.aeval z P = dirichletPoly (s + 1) θ := by
      simp only [P, dirichletPoly, map_sum, map_pow, Polynomial.aeval_X, z]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hexp : P ^ n = ∑ m ∈ Finset.range M, Polynomial.C ((P ^ n).coeff m) * Polynomial.X ^ m :=
      (P ^ n).as_sum_range_C_mul_X_pow' hdegM
    rw [← haeval, ← map_pow, hexp, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, nsmul_eq_mul, mul_one, z]
    rw [← Complex.exp_nat_mul, ← bisnomial_eq_coeff]
    congr 2
    ring
  have hmul_eq : ∀ θ : ℝ,
      dirichletPoly (s + 1) θ ^ n * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) =
        ∑ m ∈ Finset.range M,
          (bisnomial n m s : ℂ) *
            Complex.exp ((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    intro θ
    rw [hpoly_eq θ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hmul_eq]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_eq_single k]
    · rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul_I]
      simp
    · intro m _ hmk
      rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul_I]
      simp [sub_eq_zero, hmk]
    · intro hnot
      exact absurd hkM hnot
  · intro m _
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop

private lemma pi_mul_bisnomial_le_integral (n k s : ℕ) :
    Real.pi * (bisnomial n k s : ℝ) ≤
      2 * ∫ x in (0 : ℝ)..(Real.pi / 2), ‖dirichletPoly (s + 1) (2 * x)‖ ^ n := by
  have hfour := congrArg norm (fourier_coeff_bisnomial n k s)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlhs : ‖(bisnomial n k s : ℂ) * (2 * Real.pi : ℂ)‖ =
      2 * Real.pi * (bisnomial n k s : ℝ) := by
    rw [norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hpi_pos.le]
    ring
  have hle_int :
      ‖∫ θ in (-Real.pi)..Real.pi,
          dirichletPoly (s + 1) θ ^ n * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, ‖dirichletPoly (s + 1) θ‖ ^ n := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [norm_mul, norm_pow]
    have hexp_norm : ‖Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have harg : -(k : ℂ) * (θ : ℂ) * Complex.I = (((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one]
  have hint_cont : Continuous (fun θ : ℝ ↦ ‖dirichletPoly (s + 1) θ‖ ^ n) :=
    (dirichletPoly_continuous (s + 1)).norm.pow n
  have hsplit :
      ∫ θ in (-Real.pi)..Real.pi, ‖dirichletPoly (s + 1) θ‖ ^ n =
        (∫ θ in (-Real.pi)..0, ‖dirichletPoly (s + 1) θ‖ ^ n) +
          (∫ θ in (0 : ℝ)..Real.pi, ‖dirichletPoly (s + 1) θ‖ ^ n) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_cont.intervalIntegrable _ _) (hint_cont.intervalIntegrable _ _)).symm
  have hneg :
      ∫ θ in (-Real.pi)..0, ‖dirichletPoly (s + 1) θ‖ ^ n =
        ∫ θ in (0 : ℝ)..Real.pi, ‖dirichletPoly (s + 1) θ‖ ^ n := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun θ : ℝ ↦ ‖dirichletPoly (s + 1) θ‖ ^ n) (a := 0) (b := Real.pi)
    simp only [neg_zero, norm_dirichletPoly_neg] at hcomp
    exact hcomp.symm
  have hscale :
      ∫ θ in (0 : ℝ)..Real.pi, ‖dirichletPoly (s + 1) θ‖ ^ n =
        2 * ∫ x in (0 : ℝ)..(Real.pi / 2), ‖dirichletPoly (s + 1) (2 * x)‖ ^ n := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ ‖dirichletPoly (s + 1) θ‖ ^ n) (two_ne_zero : (2 : ℝ) ≠ 0)
      (a := 0) (b := Real.pi / 2)
    rw [mul_zero, mul_div_cancel₀ _ two_ne_zero, smul_eq_mul] at hcomp
    linarith
  linarith

private lemma sin_le_sub_cube_div_twelve {u : ℝ} (hu0 : 0 ≤ u) (huπ : u ≤ Real.pi) :
    Real.sin u ≤ u - u ^ 3 / 12 := by
  rcases le_or_gt u 2 with hu2 | hu2
  · let g : ℝ → ℝ := fun t ↦ (t - t ^ 3 / 12) - Real.sin t
    have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 2), 0 ≤ deriv g t := by
      intro t ht
      rw [interior_Icc] at ht
      have hdg : deriv g t = 1 - t ^ 2 / 4 - Real.cos t := by
        simp only [g]
        simp (disch := fun_prop)
        ring
      rw [hdg]
      have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
        have h := Real.sin_sq_eq_half_sub (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2] at h
        linarith
      have hsin_lb : t / 2 - (t / 2) ^ 3 / 6 ≤ Real.sin (t / 2) :=
        Real.sin_ge_sub_cube (by linarith [ht.1])
      have hlb_nonneg : 0 ≤ t / 2 - (t / 2) ^ 3 / 6 := by
        nlinarith [ht.1, ht.2]
      have hsq : (t / 2 - (t / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (t / 2) ^ 2 :=
        pow_le_pow_left₀ hlb_nonneg hsin_lb 2
      have hpoly : t ^ 2 / 4 ≤ 2 * (t / 2 - (t / 2) ^ 3 / 6) ^ 2 := by
        have h1 : 0 ≤ t ^ 2 * (6 - t ^ 2) := mul_nonneg (sq_nonneg t) (by nlinarith [ht.1, ht.2])
        have h2 : 0 ≤ (t ^ 3) ^ 2 := sq_nonneg _
        linarith [show 2 * (t / 2 - (t / 2) ^ 3 / 6) ^ 2 - t ^ 2 / 4 =
          t ^ 2 * (6 - t ^ 2) / 24 + (t ^ 3) ^ 2 / 1152 by ring]
      linarith
    have hmono : MonotoneOn g (Set.Icc 0 2) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 2) (by fun_prop) (by fun_prop) hderiv
    have hg0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu2⟩ hu0
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_self, Real.sin_zero] at hg0
    linarith
  · have hsin_sym : Real.sin u = Real.sin (Real.pi - u) := (Real.sin_pi_sub u).symm
    have hsin_le : Real.sin (Real.pi - u) ≤ Real.pi - u := Real.sin_le (sub_nonneg.mpr huπ)
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpoly : 3.15 ≤ 2 * u - u ^ 3 / 12 := by
      have hfact : 2 * u - u ^ 3 / 12 - 10 / 3 = (u - 2) * (20 - 2 * u - u ^ 2) / 12 := by
        ring
      have h1 : 0 ≤ u - 2 := by linarith
      have h2 : 0 ≤ 20 - 2 * u - u ^ 2 := by nlinarith
      have h3 : 0 ≤ (u - 2) * (20 - 2 * u - u ^ 2) / 12 :=
        div_nonneg (mul_nonneg h1 h2) (by norm_num)
      linarith [hfact, h3]
    linarith

private lemma norm_dirichletPoly_le_exp_of_mem_Ioc {q : ℕ} (hq : 2 ≤ q) {x : ℝ}
    (hx0 : 0 < x) (hxq : x ≤ Real.pi / q) :
    ‖dirichletPoly q (2 * x)‖ ≤ (q : ℝ) * Real.exp (-((q : ℝ) ^ 2 * x ^ 2 / 24)) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hxπ : x ≤ Real.pi / 2 := by
    calc
      x ≤ Real.pi / (q : ℝ) := hxq
      _ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hq_real
  have hqx_le : (q : ℝ) * x ≤ Real.pi := by
    calc
      (q : ℝ) * x ≤ (q : ℝ) * (Real.pi / (q : ℝ)) := mul_le_mul_of_nonneg_left hxq hq_pos.le
      _ = Real.pi := mul_div_cancel₀ _ hq_pos.ne'
  have hsin_x_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hsin_qx_nonneg : 0 ≤ Real.sin ((q : ℝ) * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hqx_le
  have hnorm_eq : |Real.sin x| * ‖dirichletPoly q (2 * x)‖ = |Real.sin ((q : ℝ) * x)| := by
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
      norm_sin_mul_dirichletPoly q (2 * x)
  rw [abs_of_pos hsin_x_pos, abs_of_nonneg hsin_qx_nonneg] at hnorm_eq
  have hnum : Real.sin ((q : ℝ) * x) ≤ (q : ℝ) * x * (1 - (q : ℝ) ^ 2 * x ^ 2 / 12) := by
    have h := sin_le_sub_cube_div_twelve (by positivity : 0 ≤ (q : ℝ) * x) hqx_le
    linarith [show (q : ℝ) * x - ((q : ℝ) * x) ^ 3 / 12 =
      (q : ℝ) * x * (1 - (q : ℝ) ^ 2 * x ^ 2 / 12) by ring]
  have hden : x * (1 - x ^ 2 / 6) ≤ Real.sin x := by
    have h := Real.sin_ge_sub_cube hx0.le
    linarith [show x - x ^ 3 / 6 = x * (1 - x ^ 2 / 6) by ring]
  have hx2_lt : x < 2 := by linarith
  have h1mx : 0 < 1 - x ^ 2 / 6 := by nlinarith [hx2_lt]
  have h1mqx : 0 ≤ 1 - (q : ℝ) ^ 2 * x ^ 2 / 12 := by
    have hprod : 0 ≤ (q : ℝ) * x * (1 - (q : ℝ) ^ 2 * x ^ 2 / 12) := hsin_qx_nonneg.trans hnum
    exact nonneg_of_mul_nonneg_right hprod (mul_pos hq_pos hx0)
  have hrat1 : Real.sin ((q : ℝ) * x) / ((q : ℝ) * Real.sin x) ≤
      (1 - (q : ℝ) ^ 2 * x ^ 2 / 12) / (1 - x ^ 2 / 6) := by
    rw [div_le_div_iff₀ (mul_pos hq_pos hsin_x_pos) h1mx]
    have h1 : Real.sin ((q : ℝ) * x) * (1 - x ^ 2 / 6) ≤
        ((q : ℝ) * x * (1 - (q : ℝ) ^ 2 * x ^ 2 / 12)) * (1 - x ^ 2 / 6) :=
      mul_le_mul_of_nonneg_right hnum h1mx.le
    have h2 : (1 - (q : ℝ) ^ 2 * x ^ 2 / 12) * ((q : ℝ) * (x * (1 - x ^ 2 / 6))) ≤
        (1 - (q : ℝ) ^ 2 * x ^ 2 / 12) * ((q : ℝ) * Real.sin x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden hq_pos.le) h1mqx
    linarith [show (q : ℝ) * x * (1 - (q : ℝ) ^ 2 * x ^ 2 / 12) * (1 - x ^ 2 / 6) =
      (1 - (q : ℝ) ^ 2 * x ^ 2 / 12) * ((q : ℝ) * (x * (1 - x ^ 2 / 6))) by ring]
  have hrat2 : (1 - (q : ℝ) ^ 2 * x ^ 2 / 12) / (1 - x ^ 2 / 6) ≤
      1 - (q : ℝ) ^ 2 * x ^ 2 / 24 := by
    rw [div_le_iff₀ h1mx]
    have hdiff :
        (1 - x ^ 2 / 6) * (1 - (q : ℝ) ^ 2 * x ^ 2 / 24) - (1 - (q : ℝ) ^ 2 * x ^ 2 / 12) =
          x ^ 2 * ((q : ℝ) ^ 2 - 4) / 24 + ((q : ℝ) * x ^ 2) ^ 2 / 144 := by
      ring
    have h1 : 0 ≤ x ^ 2 * ((q : ℝ) ^ 2 - 4) := mul_nonneg (sq_nonneg x) (by nlinarith)
    have h2 : 0 ≤ ((q : ℝ) * x ^ 2) ^ 2 := sq_nonneg _
    linarith [hdiff, h1, h2]
  have hexp : 1 - (q : ℝ) ^ 2 * x ^ 2 / 24 ≤ Real.exp (-((q : ℝ) ^ 2 * x ^ 2 / 24)) := by
    linarith [Real.add_one_le_exp (-((q : ℝ) ^ 2 * x ^ 2 / 24))]
  have hcomb : Real.sin ((q : ℝ) * x) / ((q : ℝ) * Real.sin x) ≤
      Real.exp (-((q : ℝ) ^ 2 * x ^ 2 / 24)) :=
    hrat1.trans (hrat2.trans hexp)
  have hdiv_eq : ‖dirichletPoly q (2 * x)‖ / (q : ℝ) =
      Real.sin ((q : ℝ) * x) / ((q : ℝ) * Real.sin x) := by
    rw [← hnorm_eq, mul_comm (Real.sin x), mul_div_mul_right _ _ hsin_x_pos.ne']
  rw [← hdiv_eq, div_le_iff₀ hq_pos] at hcomb
  simpa only [mul_comm] using hcomb

private lemma inner_integral_bound {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    ∫ x in (0 : ℝ)..(Real.pi / q), ‖dirichletPoly q (2 * x)‖ ^ n ≤
      (q : ℝ) ^ (n - 1) * Real.sqrt (6 * Real.pi) / Real.sqrt n := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let b : ℝ := (n : ℝ) * (q : ℝ) ^ 2 / 24
  have hb : 0 < b := by positivity
  have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) (Real.pi / q),
      ‖dirichletPoly q (2 * x)‖ ^ n ≤ (q : ℝ) ^ n * Real.exp (-b * x ^ 2) := by
    intro x hx
    have h1 := norm_dirichletPoly_le_exp_of_mem_Ioc hq hx.1 hx.2
    have hpow := pow_le_pow_left₀ (norm_nonneg _) h1 n
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    refine hpow.trans_eq ?_
    congr 2
    simp only [b]
    ring
  have hint_lhs : MeasureTheory.IntegrableOn (fun x : ℝ ↦ ‖dirichletPoly q (2 * x)‖ ^ n)
      (Set.Ioc 0 (Real.pi / q)) :=
    ((dirichletPoly_continuous q).comp (continuous_const.mul continuous_id)).norm.pow n
      |>.integrableOn_Ioc
  have hint_rhs : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (q : ℝ) ^ n * Real.exp (-b * x ^ 2))
      (Set.Ioc 0 (Real.pi / q)) :=
    ((integrable_exp_neg_mul_sq hb).const_mul ((q : ℝ) ^ n)).integrableOn
  have hmono1 :
      ∫ x in (0 : ℝ)..(Real.pi / q), ‖dirichletPoly q (2 * x)‖ ^ n ≤
        (q : ℝ) ^ n * ∫ x in Set.Ioc (0 : ℝ) (Real.pi / q), Real.exp (-b * x ^ 2) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    refine (MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt).trans_eq ?_
    exact MeasureTheory.integral_const_mul _ _
  have hmono2 :
      ∫ x in Set.Ioc (0 : ℝ) (Real.pi / q), Real.exp (-b * x ^ 2) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-b * x ^ 2) :=
    MeasureTheory.setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
      (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
      (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
  have hgauss : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / 2 :=
    integral_gaussian_Ioi b
  have hsqrt_eq : Real.sqrt (Real.pi / b) / 2 =
      Real.sqrt (6 * Real.pi) / ((q : ℝ) * Real.sqrt n) := by
    have hdiv : Real.pi / b = 4 * (6 * Real.pi) / ((q : ℝ) ^ 2 * (n : ℝ)) := by
      simp only [b]
      field_simp
      ring
    rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq_pos.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp
  have hpow_q : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * (q : ℝ) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
  calc
    ∫ x in (0 : ℝ)..(Real.pi / q), ‖dirichletPoly q (2 * x)‖ ^ n
      ≤ (q : ℝ) ^ n * (Real.sqrt (Real.pi / b) / 2) := by
        linarith [mul_le_mul_of_nonneg_left (hmono2.trans_eq hgauss) (pow_nonneg hq_pos.le n)]
    _ = (q : ℝ) ^ (n - 1) * Real.sqrt (6 * Real.pi) / Real.sqrt n := by
        rw [hsqrt_eq, hpow_q]
        field_simp [hq_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']

private lemma outer_integral_bound {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) :
    ∫ x in (Real.pi / q)..(Real.pi / 2), ‖dirichletPoly q (2 * x)‖ ^ n ≤
      Real.pi * (q : ℝ) ^ (n - 1) / Real.sqrt n := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hab : Real.pi / (q : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left hpi_pos.le (by norm_num) hq_real
  have hpt : ∀ x ∈ Set.Ioc (Real.pi / (q : ℝ)) (Real.pi / 2),
      ‖dirichletPoly q (2 * x)‖ ^ n ≤ (Real.pi / 2) ^ n * x ^ (-(n : ℤ)) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans (div_pos hpi_pos hq_pos) hx.1
    have hsin_lb : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx_pos.le hx.2
    have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hsin_lb
    have hnorm_eq : |Real.sin x| * ‖dirichletPoly q (2 * x)‖ = |Real.sin ((q : ℝ) * x)| := by
      simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
        norm_sin_mul_dirichletPoly q (2 * x)
    rw [abs_of_pos hsin_pos] at hnorm_eq
    have h1 : ‖dirichletPoly q (2 * x)‖ ≤ Real.pi / (2 * x) := by
      rw [← mul_div_cancel_left₀ ‖dirichletPoly q (2 * x)‖ hsin_pos.ne', hnorm_eq,
        div_le_div_iff₀ hsin_pos (by positivity)]
      have hsin1 : |Real.sin ((q : ℝ) * x)| ≤ 1 := Real.abs_sin_le_one _
      calc
        |Real.sin ((q : ℝ) * x)| * (2 * x) ≤ 1 * (2 * x) :=
          mul_le_mul_of_nonneg_right hsin1 (by positivity)
        _ = Real.pi * (2 / Real.pi * x) := by field_simp [hpi_pos.ne']
        _ ≤ Real.pi * Real.sin x := mul_le_mul_of_nonneg_left hsin_lb hpi_pos.le
    have hpow := pow_le_pow_left₀ (norm_nonneg _) h1 n
    refine hpow.trans_eq ?_
    rw [show Real.pi / (2 * x) = Real.pi / 2 * x⁻¹ by ring, mul_pow, zpow_neg,
      zpow_natCast, inv_pow]
  have hint_lhs : MeasureTheory.IntegrableOn (fun x : ℝ ↦ ‖dirichletPoly q (2 * x)‖ ^ n)
      (Set.Ioc (Real.pi / (q : ℝ)) (Real.pi / 2)) :=
    ((dirichletPoly_continuous q).comp (continuous_const.mul continuous_id)).norm.pow n
      |>.integrableOn_Ioc
  have hzero_not_mem : (0 : ℝ) ∉ Set.uIcc (Real.pi / (q : ℝ)) (Real.pi / 2) := by
    rw [Set.uIcc_of_le hab]
    intro h0
    linarith [h0.1, div_pos hpi_pos hq_pos]
  have hint_zpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(n : ℤ)))
      MeasureTheory.volume (Real.pi / (q : ℝ)) (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.zpow₀ continuousOn_id _ fun x hx ↦ Or.inl ?_
    intro hx0
    exact hzero_not_mem (hx0 ▸ hx)
  have hint_rhs : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (Real.pi / 2) ^ n * x ^ (-(n : ℤ)))
      (Set.Ioc (Real.pi / (q : ℝ)) (Real.pi / 2)) := by
    simpa only [Set.uIoc_of_le hab] using (hint_zpow.const_mul ((Real.pi / 2) ^ n)).def'
  have hzpow_le :
      ∫ x in (Real.pi / (q : ℝ))..(Real.pi / 2), x ^ (-(n : ℤ)) ≤
        ((q : ℝ) / Real.pi) ^ (n - 1) / ((n : ℝ) - 1) := by
    have hne : -(n : ℤ) ≠ -1 := by
      intro h
      have h1 : (n : ℤ) = 1 := neg_inj.mp h
      exact absurd (Nat.cast_inj.mp h1) (by omega)
    rw [integral_zpow (Or.inr ⟨hne, hzero_not_mem⟩)]
    have hexp_eq : -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) := by omega
    have hden_eq : ((-(n : ℤ) : ℤ) : ℝ) + 1 = -((n : ℝ) - 1) := by push_cast; ring
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [hexp_eq, hden_eq, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
      ← inv_pow, ← inv_pow, inv_div, inv_div, div_neg, ← neg_div, neg_sub]
    have h1 : 0 ≤ (2 / Real.pi) ^ (n - 1) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hn1_pos.le
  have hmono :
      ∫ x in (Real.pi / (q : ℝ))..(Real.pi / 2), ‖dirichletPoly q (2 * x)‖ ^ n ≤
        (Real.pi / 2) ^ n * (((q : ℝ) / Real.pi) ^ (n - 1) / ((n : ℝ) - 1)) := by
    rw [intervalIntegral.integral_of_le hab]
    refine (MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt).trans ?_
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hab]
    exact mul_le_mul_of_nonneg_left hzpow_le (by positivity)
  have halg :
      (Real.pi / 2) ^ n * (((q : ℝ) / Real.pi) ^ (n - 1) / ((n : ℝ) - 1)) =
        Real.pi * (q : ℝ) ^ (n - 1) / (((n : ℝ) - 1) * (2 : ℝ) ^ n) := by
    have hpow_pi : Real.pi ^ n = Real.pi * Real.pi ^ (n - 1) := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ']
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [div_pow, div_pow, hpow_pi]
    field_simp [hpi_pos.ne', hn1_pos.ne']
  have hsqrt_le : Real.sqrt n ≤ ((n : ℝ) - 1) * (2 : ℝ) ^ n := by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : Real.sqrt n ≤ (n : ℝ) := by
      calc
        Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq (by linarith)
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (2 : ℝ) ^ n ≤ ((n : ℝ) - 1) * (2 : ℝ) ^ n :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    exact h1.trans (h2.trans h3)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine hmono.trans ?_
  rw [halg]
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hn_pos) hsqrt_le

/-- Division-free uniform Fourier upper bound for homogeneous bisnomial coefficients:
for `1 ≤ n`, `1 ≤ s`, and every `k : ℕ`,
$\binom{n}{k}_s \sqrt{n} \le 5 (s + 1)^{n - 1}$. -/
theorem bisnomial_mul_sqrt_le {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (k : ℕ) :
    (bisnomial n k s : ℝ) * Real.sqrt n ≤ 5 * (s + 1 : ℝ) ^ (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, Real.sqrt_one, mul_one, Nat.sub_self, pow_zero]
    have hle : bisnomial 1 k s ≤ 1 := by
      simpa using bisnomial_le_pow_pred le_rfl k s
    have hle' : (bisnomial 1 k s : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith
  · set q : ℕ := s + 1
    have hq : 2 ≤ q := by omega
    have hq_cast : (q : ℝ) = (s : ℝ) + 1 := by simp [q]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hint_cont : Continuous (fun x : ℝ ↦ ‖dirichletPoly q (2 * x)‖ ^ n) :=
      ((dirichletPoly_continuous q).comp (continuous_const.mul continuous_id)).norm.pow n
    have hsplit :
        ∫ x in (0 : ℝ)..(Real.pi / 2), ‖dirichletPoly q (2 * x)‖ ^ n =
          (∫ x in (0 : ℝ)..(Real.pi / q), ‖dirichletPoly q (2 * x)‖ ^ n) +
            (∫ x in (Real.pi / q)..(Real.pi / 2), ‖dirichletPoly q (2 * x)‖ ^ n) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_cont.intervalIntegrable _ _) (hint_cont.intervalIntegrable _ _)).symm
    have h1 := inner_integral_bound hn hq
    have h2 := outer_integral_bound hn2 hq
    have hmain := pi_mul_bisnomial_le_integral n k s
    change Real.pi * (bisnomial n k s : ℝ) ≤
      2 * ∫ x in (0 : ℝ)..(Real.pi / 2), ‖dirichletPoly q (2 * x)‖ ^ n at hmain
    have hsum :
        Real.pi * (bisnomial n k s : ℝ) ≤
          2 * ((q : ℝ) ^ (n - 1) * Real.sqrt (6 * Real.pi) / Real.sqrt n +
            Real.pi * (q : ℝ) ^ (n - 1) / Real.sqrt n) := by
      linarith
    have hmul_sqrt :
        Real.pi * ((bisnomial n k s : ℝ) * Real.sqrt n) ≤
          2 * (Real.sqrt (6 * Real.pi) + Real.pi) * (q : ℝ) ^ (n - 1) := by
      have h := mul_le_mul_of_nonneg_right hsum hsqrt_pos.le
      have hrhs :
          2 * ((q : ℝ) ^ (n - 1) * Real.sqrt (6 * Real.pi) / Real.sqrt n +
              Real.pi * (q : ℝ) ^ (n - 1) / Real.sqrt n) * Real.sqrt n =
            2 * (Real.sqrt (6 * Real.pi) + Real.pi) * (q : ℝ) ^ (n - 1) := by
        field_simp [hsqrt_pos.ne']
      linarith
    have hconst : 2 * (Real.sqrt (6 * Real.pi) + Real.pi) ≤ 5 * Real.pi := by
      have hsq : Real.sqrt (6 * Real.pi) ≤ 3 / 2 * Real.pi := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 / 2 * Real.pi)]
        refine Real.sqrt_le_sqrt ?_
        nlinarith
      linarith
    have hfinal :
        Real.pi * ((bisnomial n k s : ℝ) * Real.sqrt n) ≤ Real.pi * (5 * (q : ℝ) ^ (n - 1)) := by
      calc
        Real.pi * ((bisnomial n k s : ℝ) * Real.sqrt n)
          ≤ 2 * (Real.sqrt (6 * Real.pi) + Real.pi) * (q : ℝ) ^ (n - 1) := hmul_sqrt
        _ ≤ (5 * Real.pi) * (q : ℝ) ^ (n - 1) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = Real.pi * (5 * (q : ℝ) ^ (n - 1)) := by ring
    have hres := le_of_mul_le_mul_left hfinal hpi_pos
    rwa [hq_cast] at hres

/-- Uniform Fourier upper bound for homogeneous bisnomial coefficients:
for `1 ≤ n`, `1 ≤ s`, and every `k : ℕ`,
$\binom{n}{k}_s \le \frac{5 (s + 1)^{n - 1}}{\sqrt{n}}$. -/
theorem bisnomial_le_five_mul_pow_div_sqrt {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (k : ℕ) :
    (bisnomial n k s : ℝ) ≤ 5 * ((s + 1 : ℝ) ^ (n - 1)) / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)]
  exact bisnomial_mul_sqrt_le hn hs k

end FourierBound

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Concrete witnesses on the nontrivial carriers `Fin 2`, `Fin 3`, and `ℝ` instantiating:
- shifted Vandermonde--Chu convolution at `(n₁, n₂, k, s) = (1, 2, 3, 2)` ($\binom{3}{3}_2 = 7$);
- central row-square identity at `(n, s) = (2, 2)`:
  $\sum_{k=0}^4 \binom{2}{k}_2^2 = \binom{4}{4}_2 = 19$;
- off-diagonal central product identity and strict drop at `(n, j, s) = (2, 1, 2)`
  ($\sum_{k=0}^2 \binom{3}{k}_2 \binom{1}{k}_2 = \binom{4}{2}_2 = 10 < 19$);
- row-sum pigeonhole bound at `(n, k, s) = (2, 2, 2)` (sharpness $3 \le 3$) and `(3, 3, 2)`
  (strictness $7 < 9$);
- uniform Fourier upper bound at `(n, k, s) = (2, 2, 2)` and `(4, 4, 2)`. -/
private theorem exists_bisnomial_centralBound_witness :
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 3) ∧ Nontrivial ℝ ∧
      (bisnomial (1 + 2) 3 2 =
        ∑ r ∈ Finset.range (3 + 1), bisnomial 1 r 2 * bisnomial 2 (3 - r) 2 ∧
        bisnomial (1 + 2) 3 2 = 7) ∧
      (∑ k ∈ Finset.range (2 * 2 + 1), bisnomial 2 k 2 ^ 2 = bisnomial (2 * 2) (2 * 2) 2 ∧
        bisnomial (2 * 2) (2 * 2) 2 = 19) ∧
      (∑ k ∈ Finset.range ((2 - 1) * 2 + 1), bisnomial (2 + 1) k 2 * bisnomial (2 - 1) k 2 =
        bisnomial (2 * 2) ((2 - 1) * 2) 2 ∧
        bisnomial (2 * 2) ((2 - 1) * 2) 2 = 10 ∧
        ∑ k ∈ Finset.range ((2 - 1) * 2 + 1), bisnomial (2 + 1) k 2 * bisnomial (2 - 1) k 2 <
          ∑ k ∈ Finset.range (2 * 2 + 1), bisnomial 2 k 2 ^ 2) ∧
      (bisnomial 2 2 2 = 3 ∧ bisnomial 2 2 2 ≤ (2 + 1) ^ (2 - 1) ∧
        bisnomial 3 3 2 = 7 ∧ bisnomial 3 3 2 < (2 + 1) ^ (3 - 1)) ∧
      ((bisnomial 2 2 2 : ℝ) * Real.sqrt 2 ≤ 5 * (2 + 1 : ℝ) ^ (2 - 1) ∧
        (bisnomial 2 2 2 : ℝ) ≤ 5 * ((2 + 1 : ℝ) ^ (2 - 1)) / Real.sqrt 2 ∧
        (bisnomial 4 4 2 : ℝ) * Real.sqrt 4 ≤ 5 * (2 + 1 : ℝ) ^ (4 - 1) ∧
        (bisnomial 4 4 2 : ℝ) ≤ 5 * ((2 + 1 : ℝ) ^ (4 - 1)) / Real.sqrt 4) := by
  have hb222 : bisnomial 2 2 2 = 3 := by
    rw [bisnomial_eq_choose_of_le (by omega) (le_refl 2)]
    decide
  have hb332 : bisnomial 3 3 2 = 7 := by
    have hsum := bisnomial_eq_sum_min (n := 3) (by omega) 3 2
    have h5 : Nat.choose 5 2 = 10 := by decide
    have h3 : Nat.choose 3 1 = 3 := by decide
    simp [Finset.sum_range_succ, h5, h3] at hsum
    omega
  have hb422 : bisnomial 4 2 2 = 10 := by
    rw [bisnomial_eq_choose_of_le (by omega) (le_refl 2)]
    decide
  have hb442 : bisnomial 4 4 2 = 19 := by
    have hsum := bisnomial_eq_sum_min (n := 4) (by omega) 4 2
    have h7 : Nat.choose 7 3 = 35 := by decide
    simp [Finset.sum_range_succ, h7] at hsum
    omega
  refine ⟨inferInstance, inferInstance, inferInstance,
    ⟨bisnomial_add_eq_sum 1 2 3 2, hb332⟩,
    ⟨sum_bisnomial_sq 2 2, hb442⟩,
    ⟨(bisnomial_mul_sub_central (n := 2) (j := 1) (by omega) 2).symm, hb422, ?_⟩,
    ⟨hb222, bisnomial_le_pow_pred (by omega) 2 2, hb332, by rw [hb332]; decide⟩,
    ⟨bisnomial_mul_sqrt_le (by omega) (by omega) 2,
      bisnomial_le_five_mul_pow_div_sqrt (by omega) (by omega) 2,
      bisnomial_mul_sqrt_le (by omega) (by omega) 4,
      bisnomial_le_five_mul_pow_div_sqrt (by omega) (by omega) 4⟩⟩
  rw [(bisnomial_mul_sub_central (n := 2) (j := 1) (by omega) 2).symm, sum_bisnomial_sq 2 2,
    hb422, hb442]
  decide

end ConcreteWitnesses

end PaperLib.Combinatorics
