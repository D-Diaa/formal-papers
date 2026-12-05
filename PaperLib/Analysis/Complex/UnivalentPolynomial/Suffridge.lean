module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Suffridge Polynomials, Fold-Symmetric Suffridge Polynomials, and Extremal Conjectures

This module develops Suffridge polynomials $S_{k, N}$, their boundary evaluations for $k = 1$,
$T$-fold-symmetric Suffridge-type polynomials $S^{(T)}$ of degree $N = 1 + (n - 1) T$, the class
$\mathcal{S}_N^T$ of normalized real $T$-fold-symmetric schlicht polynomials on $B(0, 1)$, the five
general-$n$ extremal conjectures of Dmitrishin–Smorodin–Stokolos–Tohaneanu (2021) and
Dmitrishin–Gray–Stokolos (2022), and unconditional proofs in the base cases $n = 1$ and $n = 2$.

## Main definitions

* `PaperLib.Polynomial.suffridgeCoeff`, `PaperLib.Polynomial.suffridge`: the classical Suffridge
  polynomials $S_{k, N} \in \mathbb{R}[X]$ and their coefficients $\sigma_{j, k}$.
* `PaperLib.Polynomial.foldSuffridgeCoeff`, `PaperLib.Polynomial.foldSuffridge`: the
  $T$-fold-symmetric Suffridge-type polynomials $S^{(T)} \in \mathbb{R}[X]$ and their coefficients.
* `PaperLib.Polynomial.IsFoldSymmetricPolynomial`, `PaperLib.Polynomial.IsFoldSymmetricSchlicht`,
  `PaperLib.Polynomial.IsExactFoldSymmetricSchlicht`: normalized real $T$-fold-symmetric polynomial
  and schlicht polynomial classes $\mathcal{S}_N^T$.
* `PaperLib.Polynomial.FoldSuffridgeUnivalentConjecture`,
  `PaperLib.Polynomial.FoldSuffridgeQuasiExtremalConjecture`,
  `PaperLib.Polynomial.FoldSuffridgeCoeffMaxConjecture`,
  `PaperLib.Polynomial.FoldSuffridgeMaxModulusConjecture`,
  `PaperLib.Polynomial.FoldSuffridgeMinDirRatioConjecture`: the five fold-symmetric extremal
  conjectures.

## Main results

* `PaperLib.Polynomial.natDegree_suffridge`, `PaperLib.Polynomial.eval_one_suffridge_one`,
  `PaperLib.Polynomial.eval_one_suffridge_one_pos`,
  `PaperLib.Polynomial.norm_aeval_suffridge_one_le_eval_one`,
  `PaperLib.Polynomial.eval_neg_one_suffridge_one`,
  `PaperLib.Polynomial.abs_eval_neg_one_div_eval_one_suffridge_one`: degree, positivity, maximum
  modulus, and closed-form boundary evaluations for $S_{1, N}$.
* `PaperLib.Polynomial.foldSuffridgeCoeff_pos`, `PaperLib.Polynomial.natDegree_foldSuffridge`,
  `PaperLib.Polynomial.norm_aeval_foldSuffridge_le_eval_one`,
  `PaperLib.Polynomial.foldSuffridge_one`, `PaperLib.Polynomial.aeval_foldSuffridge_two`,
  `PaperLib.Polynomial.inv_eval_one_mul_norm_aeval_I_foldSuffridge_two`: positivity, maximum
  modulus, and $T = 1, 2$ specializations for $S^{(T)}$.
* `PaperLib.Polynomial.injOn_ball_X_add_C_mul_X_pow_iff`,
  `PaperLib.Polynomial.isFoldSymmetricSchlicht_two_iff`,
  `PaperLib.Polynomial.eval_one_foldSuffridge_two_right`,
  `PaperLib.Polynomial.inv_eval_one_mul_norm_aeval_foldSuffridge_two`,
  `PaperLib.Polynomial.eq_foldSuffridge_two_of_minDirRatio_eq`, and
  `PaperLib.Polynomial.foldSuffridgeUnivalentConjecture_one` through
  `PaperLib.Polynomial.foldSuffridgeMinDirRatioConjecture_two`: binomial univalence
  characterization, exact $n = 2$ extremal values and uniqueness, and unconditional verification of
  all five extremal conjectures in the base cases $n = 1$ and $n = 2$.

## References

* T. J. Suffridge, *On Univalent Polynomials*, Journal of the London Mathematical Society (1969),
  `doi:10.1112/jlms/s1-44.1.496`.
* G. Schober, *Univalent Functions—Selected Topics*, Springer (1975),
  `doi:10.1007/bfb0077279`.
* T. Sheil-Small, *Complex Polynomials*, Cambridge University Press (2002),
  `doi:10.1017/cbo9780511543074`.
* D. Dmitrishin, A. Smorodin, A. Stokolos, M. Tohaneanu, *Symmetrization of Suffridge polynomials
  and approximation of $T$-symmetric Koebe functions*, Journal of Mathematical Analysis and
  Applications (2021), `doi:10.1016/j.jmaa.2021.125350`.
* D. Dmitrishin, D. Gray, A. M. Stokolos, *Some extremal problems for trinomials with fold
  symmetry*, Analysis and Mathematical Physics (2022), `doi:10.1007/s13324-022-00694-6`.
-/

public section
noncomputable section

open _root_.Polynomial
open scoped Polynomial Real

namespace PaperLib.Polynomial

private lemma coe_algebraMap_real (r : ℝ) : algebraMap ℝ ℂ r = (r : ℂ) := by rfl

private lemma norm_exp_I_mul_pi_div (T : ℕ) :
    ‖Complex.exp (Complex.I * (Real.pi / (T : ℝ)))‖ = 1 := by
  rw [show Complex.I * (Real.pi / (T : ℝ)) = ((Real.pi / (T : ℝ) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_mul_pi_div_pow {T : ℕ} (hT : 1 ≤ T) :
    Complex.exp (Complex.I * (Real.pi / (T : ℝ))) ^ T = -1 := by
  have hTc : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_nat_mul, Complex.ofReal_natCast, mul_left_comm, mul_div_cancel₀ _ hTc,
    mul_comm, Complex.exp_pi_mul_I]

/-! ### Classical Suffridge Polynomials and Boundary Evaluations -/

/-- The $j$-th coefficient
$\sigma_{j, k} = (1 - \frac{j - 1}{N}) \frac{\sin(\pi k j / (N + 1))}{\sin(\pi k / (N + 1))}$
($1 \le j \le N$) of the Suffridge polynomial $S_{k, N}$, extended by $0$ outside $[1, N]$. -/
def suffridgeCoeff (k N j : ℕ) : ℝ :=
  if 1 ≤ j ∧ j ≤ N then (1 - ((j - 1 : ℕ) : ℝ) / (N : ℝ)) *
    Real.sin (Real.pi * (k : ℝ) * (j : ℝ) / ((N : ℝ) + 1)) /
    Real.sin (Real.pi * (k : ℝ) / ((N : ℝ) + 1)) else 0

theorem suffridgeCoeff_def (k N j : ℕ) : suffridgeCoeff k N j =
    if 1 ≤ j ∧ j ≤ N then (1 - ((j - 1 : ℕ) : ℝ) / (N : ℝ)) *
      Real.sin (Real.pi * (k : ℝ) * (j : ℝ) / ((N : ℝ) + 1)) /
      Real.sin (Real.pi * (k : ℝ) / ((N : ℝ) + 1)) else 0 := by rfl

@[simp, grind =] theorem suffridgeCoeff_zero (k N : ℕ) : suffridgeCoeff k N 0 = 0 := by
  simp [suffridgeCoeff]

/-- The Suffridge polynomial $S_{k, N}(X) = \sum_{j = 1}^N \sigma_{j, k} X^j \in \mathbb{R}[X]$
introduced by T. J. Suffridge (1969). -/
def suffridge (k N : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc 1 N, Polynomial.C (suffridgeCoeff k N j) * Polynomial.X ^ j

theorem suffridge_def (k N : ℕ) : suffridge k N =
    ∑ j ∈ Finset.Icc 1 N, Polynomial.C (suffridgeCoeff k N j) * Polynomial.X ^ j := by rfl

/-- Coefficient extraction for `PaperLib.Polynomial.suffridge`. -/
@[simp, grind =] theorem coeff_suffridge (k N j : ℕ) :
    (suffridge k N).coeff j = suffridgeCoeff k N j := by
  rw [suffridge_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : 1 ≤ j ∧ j ≤ N
  · rw [Finset.sum_eq_single j]
    · simp
    · exact fun m _ hm ↦ ite_eq_right_iff.mpr fun hjm ↦ False.elim (hm hjm.symm)
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_Icc.mpr hj))
  · rw [Finset.sum_eq_zero, suffridgeCoeff, ite_eq_right hj]
    intro m hm; rw [ite_eq_right_iff]; rintro rfl; exact False.elim (hj (Finset.mem_Icc.mp hm))

private lemma sin_pi_mul_div_pos {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    0 < Real.sin (Real.pi * (k : ℝ) / ((N : ℝ) + 1)) := by
  have hklt : (k : ℝ) ≤ N := Nat.cast_le.mpr hkN
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

private lemma sin_half_suffridge_pos (N : ℕ) : 0 < Real.sin (Real.pi / (2 * (N : ℝ) + 2)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

private lemma cos_half_suffridge_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < Real.cos (Real.pi / (2 * (N : ℝ) + 2)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans (by positivity),
    ?_⟩
  rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]

/-- The linear coefficient $\sigma_{1, k}$ of $S_{k, N}$ equals $1$ whenever $1 \le k \le N$. -/
theorem suffridgeCoeff_one {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) : suffridgeCoeff k N 1 = 1 := by
  rw [suffridgeCoeff, ite_eq_left ⟨le_rfl, hk1.trans hkN⟩]; simp [(sin_pi_mul_div_pos hk1 hkN).ne']

/-- For $1 \le k \le N$, the coefficient of $X$ in `PaperLib.Polynomial.suffridge k N` is $1$. -/
theorem coeff_suffridge_one {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (suffridge k N).coeff 1 = 1 := by rw [coeff_suffridge, suffridgeCoeff_one hk1 hkN]

/-- Normalization $S_{k, N}(X) = X + \sum_{j = 2}^N \sigma_{j, k} X^j$ for $1 \le k \le N$. -/
theorem suffridge_eq_X_add_sum {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    suffridge k N = Polynomial.X +
      ∑ j ∈ Finset.Icc 2 N, Polynomial.C (suffridgeCoeff k N j) * Polynomial.X ^ j := by
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    have hN : 1 ≤ N := hk1.trans hkN; ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [suffridge_def, hIcc, Finset.sum_insert (by simp), suffridgeCoeff_one hk1 hkN, map_one,
    one_mul, pow_one]

/-- Every coefficient $\sigma_{j, 1}$ ($1 \le j \le N$) of $S_{1, N}$ is strictly positive. -/
theorem suffridgeCoeff_one_pos {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    0 < suffridgeCoeff 1 N j := by
  have hN : 1 ≤ N := hj1.trans hjN; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hjlt : ((j - 1 : ℕ) : ℝ) < N := by exact_mod_cast (by omega : j - 1 < N)
  rw [suffridgeCoeff, ite_eq_left ⟨hj1, hjN⟩]; push_cast; rw [mul_one]
  exact div_pos (mul_pos (sub_pos.mpr ((div_lt_one hNpos).mpr hjlt)) (sin_pi_mul_div_pos hj1 hjN))
    (by simpa using sin_pi_mul_div_pos le_rfl hN)

/-- Leading coefficient formula $\sigma_{N, k} = (-1)^{k + 1} / N$ for $1 \le k \le N$. -/
theorem suffridgeCoeff_top {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    suffridgeCoeff k N N = (-1 : ℝ) ^ (k + 1) / (N : ℝ) := by
  have hN : 1 ≤ N := hk1.trans hkN; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [suffridgeCoeff, ite_eq_left ⟨hN, le_rfl⟩, Nat.cast_sub hN]; push_cast
  rw [show 1 - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) by rw [one_sub_div hN0]; congr 1; ring,
    show Real.pi * (k : ℝ) * (N : ℝ) / ((N : ℝ) + 1) =
        -(Real.pi * (k : ℝ) / ((N : ℝ) + 1)) + (k : ℝ) * Real.pi by
      rw [div_eq_iff hden0, add_mul, neg_mul, div_mul_cancel₀ _ hden0]; ring,
    Real.sin_add_nat_mul_pi, Real.sin_neg,
    show (-1 : ℝ) ^ k * -Real.sin (Real.pi * (k : ℝ) / ((N : ℝ) + 1)) =
        (-1 : ℝ) ^ (k + 1) * Real.sin (Real.pi * (k : ℝ) / ((N : ℝ) + 1)) by rw [pow_succ]; ring,
    mul_div_assoc, mul_div_cancel_right₀ _ (sin_pi_mul_div_pos hk1 hkN).ne', one_div_mul_eq_div]

/-- Top degree-$N$ coefficient of `PaperLib.Polynomial.suffridge k N` for $1 \le k \le N$. -/
theorem coeff_suffridge_top {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (suffridge k N).coeff N = (-1 : ℝ) ^ (k + 1) / (N : ℝ) := by
  rw [coeff_suffridge, suffridgeCoeff_top hk1 hkN]

/-- For $1 \le k \le N$, the Suffridge polynomial $S_{k, N}$ has exact degree $N$. -/
theorem natDegree_suffridge {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (suffridge k N).natDegree = N := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [suffridge_def]; refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun j hj ↦ (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_Icc.mp hj).2⟩
  · rw [coeff_suffridge_top hk1 hkN]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (by omega))

private lemma two_mul_one_sub_cos_mul_sum_sin (M : ℕ) (θ : ℝ) :
    2 * (1 - Real.cos θ) *
        (∑ j ∈ Finset.Icc 1 M, ((M : ℝ) + 1 - (j : ℝ)) * Real.sin ((j : ℝ) * θ)) =
      ((M : ℝ) + 1) * Real.sin θ - Real.sin (((M : ℝ) + 1) * θ) := by
  let g : ℕ → ℝ := fun j ↦ ((M : ℝ) + 1 - (j : ℝ)) * Real.sin (((j : ℝ) - 1) * θ) -
    ((M : ℝ) + 2 - (j : ℝ)) * Real.sin ((j : ℝ) * θ)
  have hstep : ∀ j : ℕ, g (j + 1) - g j =
      2 * (1 - Real.cos θ) * (((M : ℝ) + 1 - (j : ℝ)) * Real.sin ((j : ℝ) * θ)) := fun j ↦ by
    dsimp only [g]; push_cast
    rw [show ((j : ℝ) + 1 - 1) * θ = (j : ℝ) * θ by ring,
      show ((j : ℝ) + 1) * θ = (j : ℝ) * θ + θ by ring,
      show ((j : ℝ) - 1) * θ = (j : ℝ) * θ - θ by ring, Real.sin_add, Real.sin_sub]; ring
  rw [Finset.mul_sum, show Finset.Icc 1 M = Finset.Ico 1 (M + 1) from rfl,
    Finset.sum_congr rfl fun j _ ↦ (hstep j).symm, Finset.sum_Ico_sub g (by omega)]
  dsimp only [g]; push_cast; simp only [sub_self, zero_mul, Real.sin_zero, mul_zero, one_mul]; ring

private lemma eval_suffridge_one_eq {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    (suffridge 1 N).eval x = (1 / ((N : ℝ) * Real.sin (Real.pi / ((N : ℝ) + 1)))) *
      ∑ j ∈ Finset.Icc 1 N, x ^ j * ((N : ℝ) + 1 - (j : ℝ)) *
        Real.sin ((j : ℝ) * (Real.pi / ((N : ℝ) + 1))) := by
  set θ : ℝ := Real.pi / ((N : ℝ) + 1)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_pos : 0 < Real.sin θ := by simpa [θ] using sin_pi_mul_div_pos le_rfl hN
  rw [suffridge_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjN⟩
  rw [eval_mul, eval_C, eval_pow, eval_X, suffridgeCoeff, ite_eq_left ⟨hj1, hjN⟩,
    Nat.cast_sub hj1]; push_cast
  rw [show Real.pi * 1 * (j : ℝ) / ((N : ℝ) + 1) = (j : ℝ) * θ by dsimp only [θ]; ring,
    show Real.pi * 1 / ((N : ℝ) + 1) = θ by dsimp only [θ]; ring]
  field_simp [hN0, hsin_pos.ne']; ring

/-- Closed-form evaluation $S_{1, N}(1) = \frac{1}{4}(1 + \frac{1}{N}) \csc^2(\frac{\pi}{2 N + 2})$
($N \ge 1$). -/
theorem eval_one_suffridge_one {N : ℕ} (hN : 1 ≤ N) : (suffridge 1 N).eval 1 =
    (1 / 4 : ℝ) * (1 + 1 / (N : ℝ)) / Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
  set θ : ℝ := Real.pi / ((N : ℝ) + 1)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hhalf : θ / 2 = Real.pi / (2 * (N : ℝ) + 2) := by
    dsimp only [θ]; rw [div_div]; congr 1; ring
  have hsin_half_pos : 0 < Real.sin (θ / 2) := hhalf ▸ sin_half_suffridge_pos N
  have hsin_pos : 0 < Real.sin θ := by simpa [θ] using sin_pi_mul_div_pos le_rfl hN
  have h1mcos : 2 * (1 - Real.cos θ) = 4 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul', Real.cos_sq']
    ring
  have hsum := two_mul_one_sub_cos_mul_sum_sin N θ
  rw [mul_div_cancel₀ _ hden0, Real.sin_pi, sub_zero, h1mcos] at hsum
  have hsum_eq : (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) ^ j * ((N : ℝ) + 1 - (j : ℝ)) *
      Real.sin ((j : ℝ) * θ)) = ((N : ℝ) + 1) * Real.sin θ / (4 * Real.sin (θ / 2) ^ 2) := by
    simp only [one_pow, one_mul]; rw [eq_div_iff (by positivity)]; linarith [hsum]
  rw [eval_suffridge_one_eq hN 1, show Real.pi / ((N : ℝ) + 1) = θ from rfl, hsum_eq, ← hhalf]
  field_simp [hN0, hsin_pos.ne', hsin_half_pos.ne']

/-- Closed-form evaluation
$S_{1, N}(-1) = -\frac{1}{4}(1 + \frac{1}{N}) \sec^2(\frac{\pi}{2 N + 2})$ ($N \ge 1$). -/
theorem eval_neg_one_suffridge_one {N : ℕ} (hN : 1 ≤ N) : (suffridge 1 N).eval (-1) =
    -((1 / 4 : ℝ) * (1 + 1 / (N : ℝ)) / Real.cos (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) := by
  set θ : ℝ := Real.pi / ((N : ℝ) + 1)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hhalf : θ / 2 = Real.pi / (2 * (N : ℝ) + 2) := by
    dsimp only [θ]; rw [div_div]; congr 1; ring
  have hcos_half_pos : 0 < Real.cos (θ / 2) := hhalf ▸ cos_half_suffridge_pos hN
  have hsin_pos : 0 < Real.sin θ := by simpa [θ] using sin_pi_mul_div_pos le_rfl hN
  have h1pcos : 2 * (1 + Real.cos θ) = 4 * Real.cos (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    ring
  have hN1θ : ((N : ℝ) + 1) * (θ + Real.pi) = (N + 2 : ℕ) * Real.pi := by
    rw [mul_add, mul_div_cancel₀ _ hden0]; push_cast; ring
  have hsum := two_mul_one_sub_cos_mul_sum_sin N (θ + Real.pi)
  rw [Real.cos_add_pi, sub_neg_eq_add, h1pcos, Real.sin_add_pi, hN1θ, Real.sin_nat_mul_pi,
    sub_zero] at hsum
  have hsum_alt : 4 * Real.cos (θ / 2) ^ 2 *
      (∑ j ∈ Finset.Icc 1 N, (-1 : ℝ) ^ j * ((N : ℝ) + 1 - (j : ℝ)) * Real.sin ((j : ℝ) * θ)) =
      -((N : ℝ) + 1) * Real.sin θ := by
    simpa only [mul_add, mul_one, Real.sin_add_nat_mul_pi,
      show ∀ j : ℕ, ((N : ℝ) + 1 - (j : ℝ)) * ((-1 : ℝ) ^ j * Real.sin ((j : ℝ) * θ)) =
          (-1 : ℝ) ^ j * ((N : ℝ) + 1 - (j : ℝ)) * Real.sin ((j : ℝ) * θ) from fun _ ↦ by ring,
      show ((N : ℝ) + 1) * -Real.sin θ = -((N : ℝ) + 1) * Real.sin θ by ring] using hsum
  have hsum_eq : (∑ j ∈ Finset.Icc 1 N, (-1 : ℝ) ^ j * ((N : ℝ) + 1 - (j : ℝ)) *
      Real.sin ((j : ℝ) * θ)) = -(((N : ℝ) + 1) * Real.sin θ) / (4 * Real.cos (θ / 2) ^ 2) := by
    rw [eq_div_iff (by positivity)]; linarith [hsum_alt]
  rw [eval_suffridge_one_eq hN (-1), show Real.pi / ((N : ℝ) + 1) = θ from rfl, hsum_eq, ← hhalf]
  field_simp [hN0, hsin_pos.ne', hcos_half_pos.ne']

/-- Boundary ratio $|S_{1, N}(-1)| / S_{1, N}(1) = \tan^2(\pi / (2(N + 1)))$ ($N \ge 1$). -/
theorem abs_eval_neg_one_div_eval_one_suffridge_one {N : ℕ} (hN : 1 ≤ N) :
    |(suffridge 1 N).eval (-1)| / (suffridge 1 N).eval 1 =
      Real.tan (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 := by
  rw [eval_neg_one_suffridge_one hN, eval_one_suffridge_one hN, abs_neg]
  set α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  rw [show Real.pi / (2 * ((N : ℝ) + 1)) = α by dsimp only [α]; congr 1; ring]
  have hnum_pos : 0 < (1 / 4 : ℝ) * (1 + 1 / (N : ℝ)) := by positivity
  have hcos : 0 < Real.cos α := cos_half_suffridge_pos hN
  have hsin : 0 < Real.sin α := sin_half_suffridge_pos N
  rw [abs_of_pos (div_pos hnum_pos (sq_pos_of_pos hcos)), Real.tan_eq_sin_div_cos, div_pow]
  field_simp [hnum_pos.ne', hcos.ne', hsin.ne']

/-- Strict positivity $S_{1, N}(1) > 0$ for $N \ge 1$. -/
theorem eval_one_suffridge_one_pos {N : ℕ} (hN : 1 ≤ N) : 0 < (suffridge 1 N).eval 1 := by
  rw [eval_one_suffridge_one hN]
  have hsin : 0 < Real.sin (Real.pi / (2 * (N : ℝ) + 2)) := sin_half_suffridge_pos N
  positivity

/-- On $\overline{B(0, 1)}$, `PaperLib.Polynomial.suffridge 1 N` attains its maximum modulus
at $1$ ($N \ge 1$). -/
theorem norm_aeval_suffridge_one_le_eval_one {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(suffridge 1 N).aeval z‖ ≤ (suffridge 1 N).eval 1 := by
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [suffridge_eq_X_add_sum le_rfl hN, map_add, aeval_X, map_sum, eval_add, eval_X, eval_finsetSum]
  refine (norm_add_le z _).trans (add_le_add hz1 ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j hj ↦ ?_)))
  rcases Finset.mem_Icc.mp hj with ⟨hj2, hjN⟩
  have hpos := suffridgeCoeff_one_pos (by omega : 1 ≤ j) hjN
  rw [map_mul, aeval_C, map_pow, aeval_X, norm_mul, norm_pow, coe_algebraMap_real,
    Complex.norm_real, Real.norm_of_nonneg hpos.le, eval_mul, eval_C, eval_pow, eval_X, one_pow,
    mul_one]
  exact mul_le_of_le_one_right hpos.le (pow_le_one₀ (norm_nonneg z) hz1)

/-! ### Fold-Symmetric Suffridge-Type Polynomials -/

/-- The $j$-th fold-symmetric coefficient ($1 \le j \le n$) of the $T$-symmetric Suffridge-type
polynomial $S^{(T)}$ of degree $1 + (n - 1) T$, extended by $0$ outside $[1, n]$. -/
def foldSuffridgeCoeff (T n j : ℕ) : ℝ :=
  if 1 ≤ j ∧ j ≤ n then (1 - (((j - 1) * T : ℕ) : ℝ) / ((1 + (n - 1) * T : ℕ) : ℝ)) *
    ∏ k ∈ Finset.Icc 1 (j - 1),
      (Real.sin (Real.pi * (2 + (T : ℝ) * ((k - 1 : ℕ) : ℝ)) /
          (2 + (T : ℝ) * ((n - 1 : ℕ) : ℝ))) /
        Real.sin (Real.pi * (T : ℝ) * (k : ℝ) / (2 + (T : ℝ) * ((n - 1 : ℕ) : ℝ)))) else 0

theorem foldSuffridgeCoeff_def (T n j : ℕ) : foldSuffridgeCoeff T n j =
    if 1 ≤ j ∧ j ≤ n then (1 - (((j - 1) * T : ℕ) : ℝ) / ((1 + (n - 1) * T : ℕ) : ℝ)) *
      ∏ k ∈ Finset.Icc 1 (j - 1),
        (Real.sin (Real.pi * (2 + (T : ℝ) * ((k - 1 : ℕ) : ℝ)) /
            (2 + (T : ℝ) * ((n - 1 : ℕ) : ℝ))) /
          Real.sin (Real.pi * (T : ℝ) * (k : ℝ) / (2 + (T : ℝ) * ((n - 1 : ℕ) : ℝ)))) else 0 := by
  rfl

@[simp, grind =] theorem foldSuffridgeCoeff_zero (T n : ℕ) : foldSuffridgeCoeff T n 0 = 0 := by
  simp [foldSuffridgeCoeff]

theorem foldSuffridgeCoeff_one {T n : ℕ} (hn : 1 ≤ n) : foldSuffridgeCoeff T n 1 = 1 := by
  rw [foldSuffridgeCoeff, ite_eq_left ⟨le_rfl, hn⟩]; simp

/-- The $T$-fold-symmetric Suffridge-type polynomial
$S^{(T)}(X) = \sum_{j = 1}^n c_{T, n, j} X^{1 + (j - 1) T} \in \mathbb{R}[X]$
(Dmitrishin–Smorodin–Stokolos–Tohaneanu 2020). -/
def foldSuffridge (T n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc 1 n, Polynomial.C (foldSuffridgeCoeff T n j) * Polynomial.X ^ (1 + (j - 1) * T)

theorem foldSuffridge_def (T n : ℕ) : foldSuffridge T n = ∑ j ∈ Finset.Icc 1 n,
    Polynomial.C (foldSuffridgeCoeff T n j) * Polynomial.X ^ (1 + (j - 1) * T) := by rfl

private lemma foldSuffridge_sin_num_pos {T n k : ℕ} (hT : 1 ≤ T) (hkn : k ≤ n - 1) (hk1 : 1 ≤ k) :
    0 < Real.sin (Real.pi * (2 + (T : ℝ) * ((k - 1 : ℕ) : ℝ)) /
      (2 + (T : ℝ) * ((n - 1 : ℕ) : ℝ))) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hklt : ((k - 1 : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k - 1 < n - 1)
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ (by positivity)).mpr ?_)
  have hmul := mul_lt_mul_of_pos_left hklt hTpos; nlinarith [Real.pi_pos]

private lemma foldSuffridge_sin_den_pos {T n k : ℕ} (hT : 1 ≤ T) (hkn : k ≤ n - 1) (hk1 : 1 ≤ k) :
    0 < Real.sin (Real.pi * (T : ℝ) * (k : ℝ) / (2 + (T : ℝ) * ((n - 1 : ℕ) : ℝ))) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hkle : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hkn
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ (by positivity)).mpr ?_)
  have hmul := mul_le_mul_of_nonneg_left hkle hTpos.le; nlinarith [Real.pi_pos]

/-- Strict positivity of the fold-symmetric Suffridge coefficients ($T \ge 1$, $1 \le j \le n$). -/
theorem foldSuffridgeCoeff_pos {T n j : ℕ} (hT : 1 ≤ T) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    0 < foldSuffridgeCoeff T n j := by
  rw [foldSuffridgeCoeff, ite_eq_left ⟨hj1, hjn⟩]
  have hden_pos : (0 : ℝ) < ((1 + (n - 1) * T : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hnum_lt : (((j - 1) * T : ℕ) : ℝ) < ((1 + (n - 1) * T : ℕ) : ℝ) := by
    have hle := Nat.mul_le_mul_right T (by omega : j - 1 ≤ n - 1)
    exact_mod_cast (by omega : (j - 1) * T < 1 + (n - 1) * T)
  refine mul_pos (sub_pos.mpr ((div_lt_one hden_pos).mpr hnum_lt)) (Finset.prod_pos fun k hk ↦ ?_)
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkj⟩
  exact div_pos (foldSuffridge_sin_num_pos hT (by omega) hk1)
    (foldSuffridge_sin_den_pos hT (by omega) hk1)

/-- Coefficient formula for `PaperLib.Polynomial.foldSuffridge T n` at any degree $m$ when
$T \ge 1$. -/
theorem coeff_foldSuffridge {T : ℕ} (hT : 1 ≤ T) (n m : ℕ) : (foldSuffridge T n).coeff m =
    if 1 ≤ m ∧ (m - 1) % T = 0 then foldSuffridgeCoeff T n ((m - 1) / T + 1) else 0 := by
  rw [foldSuffridge_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : 1 ≤ m ∧ (m - 1) % T = 0
  · rw [ite_eq_left hm]; rcases hm with ⟨hm1, hmod⟩; set q := (m - 1) / T
    have hmq : m = 1 + q * T := by
      have hdiv : q * T = m - 1 := by
        have h := Nat.div_add_mod (m - 1) T; rwa [hmod, add_zero, mul_comm] at h
      omega
    have huniq : ∀ {j : ℕ}, 1 ≤ j → m = 1 + (j - 1) * T → q = j - 1 := fun _ heq ↦
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < T) (Nat.add_left_cancel (hmq.symm.trans heq))
    by_cases hqn : q + 1 ≤ n
    · rw [Finset.sum_eq_single (q + 1)]
      · simp [hmq]
      · intro j hj hne; rw [ite_eq_right_iff]; intro heq
        have hj1 := (Finset.mem_Icc.mp hj).1; have hsub := huniq hj1 heq; omega
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hqn⟩))
    · rw [Finset.sum_eq_zero, foldSuffridgeCoeff, ite_eq_right (fun h ↦ hqn h.2)]
      intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩; rw [ite_eq_right_iff]; intro heq
      have hsub := huniq hj1 heq; omega
  · rw [ite_eq_right hm, Finset.sum_eq_zero]
    intro j _; rw [ite_eq_right_iff]; rintro rfl; exact False.elim (hm ⟨by omega, by simp⟩)

/-- Coefficient of $X^{1 + k T}$ in `PaperLib.Polynomial.foldSuffridge T n` when $T \ge 1$. -/
theorem coeff_foldSuffridge_add_mul {T : ℕ} (hT : 1 ≤ T) (n k : ℕ) :
    (foldSuffridge T n).coeff (1 + k * T) = foldSuffridgeCoeff T n (k + 1) := by
  rw [coeff_foldSuffridge hT]; have hsub : 1 + k * T - 1 = k * T := by omega
  rw [ite_eq_left ⟨by omega, by rw [hsub]; exact Nat.mul_mod_left k T⟩, hsub,
    Nat.mul_div_cancel k (by omega : 0 < T)]

/-- Constant term of `PaperLib.Polynomial.foldSuffridge T n` is zero. -/
@[simp, grind =] theorem coeff_foldSuffridge_zero (T n : ℕ) : (foldSuffridge T n).coeff 0 = 0 := by
  rw [foldSuffridge_def, finsetSum_coeff]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- Linear coefficient of `PaperLib.Polynomial.foldSuffridge T n` equals $1$ for $T \ge 1$ and
$n \ge 1$. -/
theorem coeff_foldSuffridge_one {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n) :
    (foldSuffridge T n).coeff 1 = 1 := by
  simpa using (coeff_foldSuffridge_add_mul hT n 0).trans (foldSuffridgeCoeff_one hn)

/-- Normalization $S^{(T)}(X) = X + \sum_{j = 2}^n c_{T, n, j} X^{1 + (j - 1) T}$ for $n \ge 1$. -/
theorem foldSuffridge_eq_X_add_sum {T n : ℕ} (hn : 1 ≤ n) : foldSuffridge T n = Polynomial.X +
    ∑ j ∈ Finset.Icc 2 n,
      Polynomial.C (foldSuffridgeCoeff T n j) * Polynomial.X ^ (1 + (j - 1) * T) := by
  have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [foldSuffridge_def, hIcc, Finset.sum_insert (by simp), foldSuffridgeCoeff_one hn, map_one,
    one_mul]; simp

/-- Leading coefficient identity $c_{T, n, n} = 1 / (1 + (n - 1) T)$ for $T \ge 1$ and $n \ge 1$. -/
theorem foldSuffridgeCoeff_top {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n) :
    foldSuffridgeCoeff T n n = 1 / ((1 + (n - 1) * T : ℕ) : ℝ) := by
  rw [foldSuffridgeCoeff, ite_eq_left ⟨hn, le_rfl⟩, Finset.prod_div_distrib]
  set D : ℝ := 2 + (T : ℝ) * ((n - 1 : ℕ) : ℝ); have hD0 : D ≠ 0 := by positivity
  have hden_ne : (∏ k ∈ Finset.Icc 1 (n - 1), Real.sin (Real.pi * (T : ℝ) * (k : ℝ) / D)) ≠ 0 :=
    (Finset.prod_pos fun k hk ↦
      foldSuffridge_sin_den_pos hT (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hk).1).ne'
  have hprod_eq : (∏ k ∈ Finset.Icc 1 (n - 1),
      Real.sin (Real.pi * (2 + (T : ℝ) * ((k - 1 : ℕ) : ℝ)) / D)) =
      ∏ k ∈ Finset.Icc 1 (n - 1), Real.sin (Real.pi * (T : ℝ) * (k : ℝ) / D) := by
    refine Finset.prod_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk; have h := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h₁ := (Finset.mem_Icc.mp hk₁).2; have h₂ := (Finset.mem_Icc.mp hk₂).2; omega
    · intro k hk; have h := Finset.mem_Icc.mp hk
      exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      rw [show Real.pi * (2 + (T : ℝ) * ((k - 1 : ℕ) : ℝ)) / D =
          Real.pi - Real.pi * (T : ℝ) * ((n - k : ℕ) : ℝ) / D by
        rw [div_eq_iff hD0, sub_mul, div_mul_cancel₀ _ hD0]; dsimp only [D]
        rw [Nat.cast_sub hk1, Nat.cast_sub hn, Nat.cast_sub (by omega : k ≤ n)]; push_cast; ring,
        Real.sin_pi_sub]
  rw [hprod_eq, div_self hden_ne, mul_one,
    one_sub_div (by exact_mod_cast (by omega : 1 + (n - 1) * T ≠ 0))]; congr 1; push_cast; ring

/-- Top degree-$(1 + (n - 1) T)$ coefficient of `PaperLib.Polynomial.foldSuffridge T n`. -/
theorem coeff_foldSuffridge_top {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n) :
    (foldSuffridge T n).coeff (1 + (n - 1) * T) = 1 / ((1 + (n - 1) * T : ℕ) : ℝ) := by
  rw [coeff_foldSuffridge_add_mul hT, Nat.sub_add_cancel hn, foldSuffridgeCoeff_top hT hn]

/-- Exact degree $\deg S^{(T)} = 1 + (n - 1) T$ for $T \ge 1$ and $n \ge 1$. -/
theorem natDegree_foldSuffridge {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n) :
    (foldSuffridge T n).natDegree = 1 + (n - 1) * T := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [foldSuffridge_def]; refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun j hj ↦ (natDegree_C_mul_X_pow_le _ _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right T (Nat.sub_le_sub_right (Finset.mem_Icc.mp hj).2 1)) 1)⟩
  · rw [coeff_foldSuffridge_top hT hn]
    exact one_div_ne_zero (by exact_mod_cast (by omega : 1 + (n - 1) * T ≠ 0))

/-- Strict positivity of $S^{(T)}(1)$ for $T \ge 1$ and $n \ge 1$. -/
theorem eval_one_foldSuffridge_pos {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n) :
    0 < (foldSuffridge T n).eval 1 := by
  rw [foldSuffridge_eq_X_add_sum hn, eval_add, eval_X, eval_finsetSum]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 2 n,
      (Polynomial.C (foldSuffridgeCoeff T n j) * Polynomial.X ^ (1 + (j - 1) * T)).eval 1 := by
    refine Finset.sum_nonneg fun j hj ↦ ?_; rcases Finset.mem_Icc.mp hj with ⟨hj2, hjn⟩
    rw [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    exact (foldSuffridgeCoeff_pos hT (by omega) hjn).le
  linarith

/-- On $\overline{B(0, 1)}$, `PaperLib.Polynomial.foldSuffridge T n` attains its maximum modulus
at $1$. -/
theorem norm_aeval_foldSuffridge_le_eval_one {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(foldSuffridge T n).aeval z‖ ≤ (foldSuffridge T n).eval 1 := by
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [foldSuffridge_eq_X_add_sum hn, map_add, aeval_X, map_sum, eval_add, eval_X, eval_finsetSum]
  refine (norm_add_le z _).trans (add_le_add hz1 ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j hj ↦ ?_)))
  rcases Finset.mem_Icc.mp hj with ⟨hj2, hjn⟩
  have hpos := foldSuffridgeCoeff_pos hT (by omega) hjn
  rw [map_mul, aeval_C, map_pow, aeval_X, norm_mul, norm_pow, coe_algebraMap_real,
    Complex.norm_real, Real.norm_of_nonneg hpos.le, eval_mul, eval_C, eval_pow, eval_X, one_pow,
    mul_one]
  exact mul_le_of_le_one_right hpos.le (pow_le_one₀ (norm_nonneg z) hz1)

private lemma prod_Ico_div_eq (f : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j)
    (hne : ∀ k ∈ Finset.Icc 1 j, f k ≠ 0) :
    (∏ k ∈ Finset.Ico 1 j, f (k + 1) / f k) = f j / f 1 := by
  induction j, hj using Nat.le_induction with
  | base => exact (div_self (hne 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))).symm
  | succ m hm ih =>
    have hsub : ∀ k ∈ Finset.Icc 1 m, f k ≠ 0 := fun k hk ↦
      hne k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2.trans (by omega)⟩)
    rw [Finset.prod_Ico_succ_top hm, ih hsub, mul_comm,
      div_mul_div_cancel₀ (hne m (Finset.mem_Icc.mpr ⟨hm, by omega⟩))]

/-- At $T = 1$, $S^{(1)}$ coincides with the Suffridge polynomial $S_{1, n}$ ($n \ge 1$). -/
theorem foldSuffridge_one {n : ℕ} (hn : 1 ≤ n) : foldSuffridge 1 n = suffridge 1 n := by
  rw [foldSuffridge_eq_X_add_sum hn, suffridge_eq_X_add_sum le_rfl hn]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rcases Finset.mem_Icc.mp hj with ⟨hj2, hjn⟩
  have hj1 : 1 ≤ j := by omega
  rw [show 1 + (j - 1) * 1 = j by omega]; congr 2
  rw [foldSuffridgeCoeff, suffridgeCoeff, ite_eq_left ⟨hj1, hjn⟩, ite_eq_left ⟨hj1, hjn⟩,
    Nat.mul_one, show 1 + (n - 1) * 1 = n by omega]; push_cast
  have hD : 2 + 1 * ((n - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by rw [Nat.cast_sub hn]; push_cast; ring
  rw [hD, show Finset.Icc 1 (j - 1) = Finset.Ico 1 j by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  let f : ℕ → ℝ := fun k ↦ Real.sin (Real.pi * (k : ℝ) / ((n : ℝ) + 1))
  have hprod : (∏ k ∈ Finset.Ico 1 j,
      Real.sin (Real.pi * (2 + 1 * ((k - 1 : ℕ) : ℝ)) / ((n : ℝ) + 1)) /
        Real.sin (Real.pi * 1 * (k : ℝ) / ((n : ℝ) + 1))) =
      ∏ k ∈ Finset.Ico 1 j, f (k + 1) / f k := Finset.prod_congr rfl fun k hk ↦ by
    dsimp only [f]; rw [Nat.cast_sub (Finset.mem_Ico.mp hk).1]; push_cast; congr 2 <;> ring
  have htel := prod_Ico_div_eq f hj1 fun k hk ↦
    (sin_pi_mul_div_pos (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans hjn)).ne'
  rw [hprod, htel]; dsimp only [f]; push_cast; rw [mul_one, ← mul_div_assoc]

private lemma two_mul_sub_one_pos {n : ℕ} (hn : 1 ≤ n) : 0 < 2 * (n : ℝ) - 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Explicit linear-progression formula at $T = 2$: $c_{2, n, j} = (2 n + 1 - 2 j) / (2 n - 1)$ for
$1 \le j \le n$. -/
theorem foldSuffridgeCoeff_two {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    foldSuffridgeCoeff 2 n j = (2 * (n : ℝ) + 1 - 2 * (j : ℝ)) / (2 * (n : ℝ) - 1) := by
  have hn : 1 ≤ n := hj1.trans hjn
  rw [foldSuffridgeCoeff, ite_eq_left ⟨hj1, hjn⟩]
  have hprod : (∏ k ∈ Finset.Icc 1 (j - 1),
      Real.sin (Real.pi * (2 + ((2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) /
          (2 + ((2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ))) /
        Real.sin (Real.pi * ((2 : ℕ) : ℝ) * (k : ℝ) /
          (2 + ((2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)))) = 1 := Finset.prod_eq_one fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkj⟩
    have hsin_ne := (foldSuffridge_sin_den_pos (by omega : 1 ≤ 2) (by omega : k ≤ n - 1) hk1).ne'
    rw [show Real.pi * (2 + ((2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) /
        (2 + ((2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) =
        Real.pi * ((2 : ℕ) : ℝ) * (k : ℝ) / (2 + ((2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) by
      rw [Nat.cast_sub hk1]; push_cast; ring, div_self hsin_ne]
  rw [hprod, mul_one, show ((1 + (n - 1) * 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 by
      push_cast; rw [Nat.cast_sub hn]; push_cast; ring,
    show (((j - 1) * 2 : ℕ) : ℝ) = 2 * (j : ℝ) - 2 by
      push_cast; rw [Nat.cast_sub hj1]; push_cast; ring,
    one_sub_div (two_mul_sub_one_pos hn).ne']; congr 1; ring

/-- Odd-symmetry conjugation identity $S^{(2)}(z) = -i S_{n, 2 n - 1}(i z)$ ($n \ge 1$). -/
theorem aeval_foldSuffridge_two {n : ℕ} (h : 1 ≤ n) (z : ℂ) :
    (foldSuffridge 2 n).aeval z = -Complex.I * (suffridge n (2 * n - 1)).aeval (Complex.I * z) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n_den : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
  have hsub_set : (Finset.Icc 1 n).image (fun j ↦ 1 + (j - 1) * 2) ⊆ Finset.Icc 1 (2 * n - 1) := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [suffridge_def, map_sum, ← Finset.sum_subset hsub_set]
  · rw [Finset.sum_image]
    · rw [foldSuffridge_def, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      set m := 1 + (j - 1) * 2
      have hsuff :
          suffridgeCoeff n (2 * n - 1) m = (-1 : ℝ) ^ (j - 1) * foldSuffridgeCoeff 2 n j := by
        rw [suffridgeCoeff, ite_eq_left ⟨by omega, by omega⟩, h2n_den,
          foldSuffridgeCoeff_two hj1 hjn, show Real.pi * (n : ℝ) / (2 * (n : ℝ)) = Real.pi / 2 by
            field_simp [hn0], show Real.pi * (n : ℝ) * (m : ℝ) / (2 * (n : ℝ)) =
              Real.pi / 2 + ((j - 1 : ℕ) : ℝ) * Real.pi by
            rw [div_eq_iff (by positivity)]; dsimp only [m]; push_cast; ring,
          Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, div_one,
          show ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring,
          show ((m - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 2 by
            rw [show m - 1 = (j - 1) * 2 by omega]; push_cast; rw [Nat.cast_sub hj1]; push_cast
            ring, one_sub_div (two_mul_sub_one_pos h).ne']; ring
      rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, aeval_C, map_pow, aeval_X, hsuff,
        coe_algebraMap_real, coe_algebraMap_real]; push_cast
      have hIpow : (Complex.I * z) ^ m = Complex.I * (-1 : ℂ) ^ (j - 1) * z ^ m := by
        rw [mul_pow, show Complex.I ^ m = Complex.I * (-1 : ℂ) ^ (j - 1) by
          dsimp only [m]; rw [pow_add, pow_one, mul_comm (j - 1) 2, pow_mul, Complex.I_sq],
          mul_assoc]
      have hsign : (-1 : ℂ) ^ (j - 1) * (-1 : ℂ) ^ (j - 1) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [hIpow]; calc (foldSuffridgeCoeff 2 n j : ℂ) * z ^ m
        _ = (-Complex.I * Complex.I) * ((-1 : ℂ) ^ (j - 1) * (-1 : ℂ) ^ (j - 1)) *
              (foldSuffridgeCoeff 2 n j : ℂ) * z ^ m := by
            rw [neg_mul, Complex.I_mul_I, neg_neg, hsign, one_mul, one_mul]
        _ = -Complex.I * ((-1 : ℂ) ^ (j - 1) * (foldSuffridgeCoeff 2 n j : ℂ) *
              (Complex.I * (-1 : ℂ) ^ (j - 1) * z ^ m)) := by ring
    · intro j₁ hj₁ j₂ hj₂ heq; dsimp only at heq
      have h₁ := (Finset.mem_Icc.mp hj₁).1; have h₂ := (Finset.mem_Icc.mp hj₂).1; omega
  · intro m hm hnot; rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · have hsuff0 : suffridgeCoeff n (2 * n - 1) (2 * q) = 0 := by
        rw [suffridgeCoeff, ite_eq_left ⟨hm1, hm2⟩, h2n_den,
          show Real.pi * (n : ℝ) * ((2 * q : ℕ) : ℝ) / (2 * (n : ℝ)) = (q : ℝ) * Real.pi by
            rw [div_eq_iff (by positivity)]; push_cast; ring,
          Real.sin_nat_mul_pi, mul_zero, zero_div]
      simp [hsuff0]
    · exact False.elim (hnot (Finset.mem_image.mpr ⟨q + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by omega⟩))

/-- Closed-form boundary evaluation $S^{(2)}(1) = n^2 / (2 n - 1)$ for $n \ge 1$. -/
theorem eval_one_foldSuffridge_two {n : ℕ} (hn : 1 ≤ n) :
    (foldSuffridge 2 n).eval 1 = (n : ℝ) ^ 2 / (2 * (n : ℝ) - 1) := by
  rw [foldSuffridge_def, eval_finsetSum]
  have hcongr : (∑ j ∈ Finset.Icc 1 n,
      (Polynomial.C (foldSuffridgeCoeff 2 n j) * Polynomial.X ^ (1 + (j - 1) * 2)).eval 1) =
      (∑ j ∈ Finset.Icc 1 n, (2 * (n : ℝ) + 1 - 2 * (j : ℝ))) / (2 * (n : ℝ) - 1) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    rw [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, foldSuffridgeCoeff_two hj1 hjn]
  rw [hcongr]; congr 1; let f : ℕ → ℝ := fun j ↦ ((j : ℝ) - 1) * (2 * (n : ℝ) + 1 - (j : ℝ))
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl,
    show (∑ j ∈ Finset.Ico 1 (n + 1), (2 * (n : ℝ) + 1 - 2 * (j : ℝ))) =
      ∑ j ∈ Finset.Ico 1 (n + 1), (f (j + 1) - f j) from
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; push_cast; ring,
    Finset.sum_Ico_sub f (by omega)]; dsimp only [f]; push_cast; ring

/-- Closed-form imaginary-axis evaluation $S^{(2)}(i) = i \cdot n / (2 n - 1)$ for $n \ge 1$. -/
theorem aeval_I_foldSuffridge_two {n : ℕ} (hn : 1 ≤ n) :
    (foldSuffridge 2 n).aeval Complex.I = Complex.I * (((n : ℝ) / (2 * (n : ℝ) - 1) : ℝ) : ℂ) := by
  rw [foldSuffridge_def, map_sum]
  have hcongr : (∑ j ∈ Finset.Icc 1 n, (Polynomial.C (foldSuffridgeCoeff 2 n j) *
      Polynomial.X ^ (1 + (j - 1) * 2)).aeval Complex.I) = Complex.I *
        (((∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j - 1) * (2 * (n : ℝ) + 1 - 2 * (j : ℝ))) /
          (2 * (n : ℝ) - 1) : ℝ) : ℂ) := by
    rw [Finset.sum_div, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    rw [map_mul, aeval_C, map_pow, aeval_X, foldSuffridgeCoeff_two hj1 hjn, coe_algebraMap_real,
      show Complex.I ^ (1 + (j - 1) * 2) = Complex.I * (-1 : ℂ) ^ (j - 1) by
        rw [pow_add, pow_one, mul_comm (j - 1) 2, pow_mul, Complex.I_sq]]; push_cast; ring
  rw [hcongr]; congr 3; let g : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * ((n : ℝ) + 1 - (j : ℝ))
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl,
    show (∑ j ∈ Finset.Ico 1 (n + 1), (-1 : ℝ) ^ (j - 1) * (2 * (n : ℝ) + 1 - 2 * (j : ℝ))) =
      ∑ j ∈ Finset.Ico 1 (n + 1), (g (j + 1) - g j) from Finset.sum_congr rfl fun j hj ↦ by
        have hpow_j : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j - 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_Ico.mp hj).1, pow_succ]
          ring
        dsimp only [g]; rw [pow_succ, hpow_j]; push_cast; ring,
    Finset.sum_Ico_sub g (by omega)]; dsimp only [g]; push_cast; ring

/-- Directional modulus ratio $\frac{1}{S^{(2)}(1)} |S^{(2)}(i)| = \frac{1}{n}$ for $n \ge 1$. -/
theorem inv_eval_one_mul_norm_aeval_I_foldSuffridge_two {n : ℕ} (hn : 1 ≤ n) :
    (1 / (foldSuffridge 2 n).eval 1) * ‖(foldSuffridge 2 n).aeval Complex.I‖ = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_pos : 0 < 2 * (n : ℝ) - 1 := two_mul_sub_one_pos hn
  rw [eval_one_foldSuffridge_two hn, aeval_I_foldSuffridge_two hn, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hn_pos hden_pos).le, one_div_div,
    div_mul_div_comm, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hn_pos.ne') hden_pos.ne')
      hn_pos.ne']; ring

/-! ### Class $\mathcal{S}_N^T$, Open Extremal Conjectures, and Base Cases $n = 1, 2$ -/

/-- Normalized $T$-fold-symmetric real polynomial of order at most $n$: $P(0) = 0$, $P'(0) = 1$,
$\deg P \le 1 + (n - 1) T$, and all nonzero exponents lie in $\{1 + j T : 0 \le j < n\}$. -/
def IsFoldSymmetricPolynomial (T n : ℕ) (P : ℝ[X]) : Prop :=
  P.coeff 0 = 0 ∧ P.coeff 1 = 1 ∧ P.natDegree ≤ 1 + (n - 1) * T ∧
    ∀ m : ℕ, P.coeff m ≠ 0 → ∃ j < n, m = 1 + j * T

@[grind =] theorem isFoldSymmetricPolynomial_iff {T n : ℕ} {P : ℝ[X]} :
    IsFoldSymmetricPolynomial T n P ↔ P.coeff 0 = 0 ∧ P.coeff 1 = 1 ∧
      P.natDegree ≤ 1 + (n - 1) * T ∧ ∀ m : ℕ, P.coeff m ≠ 0 → ∃ j < n, m = 1 + j * T := by rfl

/-- Class $\mathcal{S}_N^T$ ($N = 1 + (n - 1) T$): normalized real $T$-fold-symmetric polynomials
univalent on `Metric.ball (0 : ℂ) 1`. -/
def IsFoldSymmetricSchlicht (T n : ℕ) (P : ℝ[X]) : Prop :=
  IsFoldSymmetricPolynomial T n P ∧ Complex.IsSchlicht (fun z : ℂ ↦ P.aeval z)

@[grind =] theorem isFoldSymmetricSchlicht_iff {T n : ℕ} {P : ℝ[X]} :
    IsFoldSymmetricSchlicht T n P ↔
      IsFoldSymmetricPolynomial T n P ∧ Complex.IsSchlicht (fun z : ℂ ↦ P.aeval z) := by rfl

/-- Exact-degree normalized real $T$-fold-symmetric schlicht polynomials of degree
$N = 1 + (n - 1) T$. -/
def IsExactFoldSymmetricSchlicht (T n : ℕ) (P : ℝ[X]) : Prop :=
  IsFoldSymmetricSchlicht T n P ∧ P.natDegree = 1 + (n - 1) * T

@[grind =] theorem isExactFoldSymmetricSchlicht_iff {T n : ℕ} {P : ℝ[X]} :
    IsExactFoldSymmetricSchlicht T n P ↔
      IsFoldSymmetricSchlicht T n P ∧ P.natDegree = 1 + (n - 1) * T := by rfl

/-- For $T \ge 1$ and $n \ge 1$, `PaperLib.Polynomial.foldSuffridge T n` is normalized
$T$-fold-symmetric. -/
theorem isFoldSymmetricPolynomial_foldSuffridge {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n) :
    IsFoldSymmetricPolynomial T n (foldSuffridge T n) := by
  refine ⟨coeff_foldSuffridge_zero T n, coeff_foldSuffridge_one hT hn,
    (natDegree_foldSuffridge hT hn).le, fun m hm ↦ ?_⟩
  rw [coeff_foldSuffridge hT] at hm; by_cases hmod : 1 ≤ m ∧ (m - 1) % T = 0
  · rw [ite_eq_left hmod] at hm; refine ⟨(m - 1) / T, ?_, ?_⟩
    · by_contra hge; rw [foldSuffridgeCoeff, ite_eq_right (by omega)] at hm; exact hm rfl
    · have hdiv := Nat.div_add_mod (m - 1) T; rw [hmod.2, add_zero, mul_comm] at hdiv; omega
  · rw [ite_eq_right hmod] at hm; exact False.elim (hm rfl)

/-- **Univalence conjecture for $T$-fold-symmetric Suffridge polynomials**: $S^{(T)}$ is univalent
on $B(0, 1)$ (Dmitrishin–Smorodin–Stokolos–Tohaneanu 2020; Dmitrishin–Gray–Stokolos 2022). -/
def FoldSuffridgeUnivalentConjecture (T n : ℕ) : Prop :=
  Complex.IsSchlicht (fun z : ℂ ↦ (foldSuffridge T n).aeval z)

@[grind =] theorem foldSuffridgeUnivalentConjecture_iff {T n : ℕ} :
    FoldSuffridgeUnivalentConjecture T n ↔
      Complex.IsSchlicht (fun z : ℂ ↦ (foldSuffridge T n).aeval z) := by rfl

/-- **Ruscheweyh quasi-extremality conjecture for $T$-fold-symmetric Suffridge polynomials**:
$S^{(T)}$ is univalent on $B(0, 1)$ and all roots of $(S^{(T)})'$ lie on the unit circle
(Dmitrishin–Smorodin–Stokolos–Tohaneanu 2020; Dmitrishin–Gray–Stokolos 2022). -/
def FoldSuffridgeQuasiExtremalConjecture (T n : ℕ) : Prop :=
  Complex.IsSchlicht (fun z : ℂ ↦ (foldSuffridge T n).aeval z) ∧
    ∀ z : ℂ, ((foldSuffridge T n).map (algebraMap ℝ ℂ)).derivative.IsRoot z → ‖z‖ = 1

@[grind =] theorem foldSuffridgeQuasiExtremalConjecture_iff {T n : ℕ} :
    FoldSuffridgeQuasiExtremalConjecture T n ↔
      Complex.IsSchlicht (fun z : ℂ ↦ (foldSuffridge T n).aeval z) ∧
        ∀ z : ℂ, ((foldSuffridge T n).map (algebraMap ℝ ℂ)).derivative.IsRoot z → ‖z‖ = 1 := by rfl

/-- **Coefficient-maximality conjecture for $T$-fold-symmetric Suffridge polynomials**: $S^{(T)}$
maximizes $|a_k|$ for every $k$ over all $P \in \mathcal{S}_N^T$ ($N = 1 + (n - 1) T$) with leading
coefficient $1 / N$ (Dmitrishin–Smorodin–Stokolos–Tohaneanu 2020; Dmitrishin–Gray–Stokolos 2022). -/
def FoldSuffridgeCoeffMaxConjecture (T n : ℕ) : Prop :=
  IsExactFoldSymmetricSchlicht T n (foldSuffridge T n) ∧
    ∀ P : ℝ[X], IsFoldSymmetricSchlicht T n P →
      P.coeff (1 + (n - 1) * T) = 1 / ((1 + (n - 1) * T : ℕ) : ℝ) →
        ∀ k : ℕ, |P.coeff k| ≤ (foldSuffridge T n).coeff k

@[grind =] theorem foldSuffridgeCoeffMaxConjecture_iff {T n : ℕ} :
    FoldSuffridgeCoeffMaxConjecture T n ↔ IsExactFoldSymmetricSchlicht T n (foldSuffridge T n) ∧
      ∀ P : ℝ[X], IsFoldSymmetricSchlicht T n P →
        P.coeff (1 + (n - 1) * T) = 1 / ((1 + (n - 1) * T : ℕ) : ℝ) →
          ∀ k : ℕ, |P.coeff k| ≤ (foldSuffridge T n).coeff k := by rfl

/-- **Maximum-modulus conjecture for $T$-fold-symmetric Suffridge polynomials**:
$\max_{P \in \mathcal{S}_N^T} \max_{\|z\| \le 1} |P(z)| = S^{(T)}(1)$ for $N = 1 + (n - 1) T$
(Dmitrishin–Smorodin–Stokolos–Tohaneanu 2020; Dmitrishin–Gray–Stokolos 2022). -/
def FoldSuffridgeMaxModulusConjecture (T n : ℕ) : Prop :=
  IsExactFoldSymmetricSchlicht T n (foldSuffridge T n) ∧
    ∀ P : ℝ[X], IsFoldSymmetricSchlicht T n P →
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖P.aeval z‖ ≤ (foldSuffridge T n).eval 1

@[grind =] theorem foldSuffridgeMaxModulusConjecture_iff {T n : ℕ} :
    FoldSuffridgeMaxModulusConjecture T n ↔ IsExactFoldSymmetricSchlicht T n (foldSuffridge T n) ∧
      ∀ P : ℝ[X], IsFoldSymmetricSchlicht T n P →
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖P.aeval z‖ ≤ (foldSuffridge T n).eval 1 := by rfl

/-- **Minimum directional-modulus ratio conjecture for $T$-fold-symmetric Suffridge polynomials**:
$S^{(T)}$ minimizes $|P(e^{i\pi / T})| / P(1)$ over $P \in \mathcal{S}_N^T$ ($N = 1 + (n - 1) T$)
(Dmitrishin–Smorodin–Stokolos–Tohaneanu 2020; Dmitrishin–Gray–Stokolos 2022). -/
def FoldSuffridgeMinDirRatioConjecture (T n : ℕ) : Prop :=
  IsExactFoldSymmetricSchlicht T n (foldSuffridge T n) ∧
    ∀ P : ℝ[X], IsFoldSymmetricSchlicht T n P →
      (1 / (foldSuffridge T n).eval 1) *
          ‖(foldSuffridge T n).aeval (Complex.exp (Complex.I * (Real.pi / (T : ℝ))))‖ ≤
        (1 / P.eval 1) * ‖P.aeval (Complex.exp (Complex.I * (Real.pi / (T : ℝ))))‖

@[grind =] theorem foldSuffridgeMinDirRatioConjecture_iff {T n : ℕ} :
    FoldSuffridgeMinDirRatioConjecture T n ↔ IsExactFoldSymmetricSchlicht T n (foldSuffridge T n) ∧
      ∀ P : ℝ[X], IsFoldSymmetricSchlicht T n P →
        (1 / (foldSuffridge T n).eval 1) *
            ‖(foldSuffridge T n).aeval (Complex.exp (Complex.I * (Real.pi / (T : ℝ))))‖ ≤
          (1 / P.eval 1) * ‖P.aeval (Complex.exp (Complex.I * (Real.pi / (T : ℝ))))‖ := by rfl

/-- Ruscheweyh quasi-extremality of $S^{(T)}$ implies univalence of $S^{(T)}$. -/
theorem FoldSuffridgeQuasiExtremalConjecture.univalent {T n : ℕ}
    (h : FoldSuffridgeQuasiExtremalConjecture T n) : FoldSuffridgeUnivalentConjecture T n := by
  exact h.1

/-- Coefficient maximality of $S^{(T)}$ implies univalence of $S^{(T)}$. -/
theorem FoldSuffridgeCoeffMaxConjecture.univalent {T n : ℕ}
    (h : FoldSuffridgeCoeffMaxConjecture T n) : FoldSuffridgeUnivalentConjecture T n := by
  exact h.1.1.2

/-! #### Base case $n = 1$: linear monomial $S^{(T)} = X$ -/

/-- For $n = 1$, `PaperLib.Polynomial.foldSuffridge T 1` is the linear monomial $X$. -/
theorem foldSuffridge_one_right (T : ℕ) : foldSuffridge T 1 = Polynomial.X := by
  rw [foldSuffridge_eq_X_add_sum le_rfl]; simp

/-- Every normalized $T$-fold-symmetric polynomial of order $n = 1$ equals $X$. -/
theorem eq_X_of_isFoldSymmetricPolynomial_one {T : ℕ} {P : ℝ[X]}
    (hP : IsFoldSymmetricPolynomial T 1 P) : P = Polynomial.X := by
  ext m; rcases eq_or_ne m 1 with rfl | hm
  · simp [hP.2.1]
  · rw [coeff_X, ite_eq_right (Ne.symm hm)]; by_contra hne
    rcases hP.2.2.2 m hne with ⟨j, hj1, rfl⟩; obtain rfl : j = 0 := by omega
    exact hm (by simp)

private lemma isExactFoldSymmetricSchlicht_foldSuffridge_one (T : ℕ) :
    IsExactFoldSymmetricSchlicht T 1 (foldSuffridge T 1) := by
  rw [foldSuffridge_one_right]
  refine ⟨⟨⟨coeff_X_zero, coeff_X_one, by simp, fun m hm ↦ ?_⟩,
    Complex.isSchlicht_id.congr fun _ _ ↦ by simp⟩, by simp⟩
  rw [coeff_X] at hm; by_cases h1 : 1 = m
  · subst h1; exact ⟨0, Nat.zero_lt_one, by simp⟩
  · rw [ite_eq_right h1] at hm; exact False.elim (hm rfl)

/-- Unconditional validity of `PaperLib.Polynomial.FoldSuffridgeUnivalentConjecture` for $n = 1$. -/
theorem foldSuffridgeUnivalentConjecture_one (T : ℕ) : FoldSuffridgeUnivalentConjecture T 1 := by
  exact (isExactFoldSymmetricSchlicht_foldSuffridge_one T).1.2

/-- Unconditional validity of `PaperLib.Polynomial.FoldSuffridgeQuasiExtremalConjecture` for
$n = 1$. -/
theorem foldSuffridgeQuasiExtremalConjecture_one (T : ℕ) :
    FoldSuffridgeQuasiExtremalConjecture T 1 := by
  refine ⟨foldSuffridgeUnivalentConjecture_one T, fun _ hz ↦ ?_⟩
  rw [foldSuffridge_one_right, Polynomial.map_X, derivative_X, IsRoot.def, eval_one] at hz
  exact False.elim (one_ne_zero hz)

/-- Unconditional validity of `PaperLib.Polynomial.FoldSuffridgeCoeffMaxConjecture` for $n = 1$. -/
theorem foldSuffridgeCoeffMaxConjecture_one (T : ℕ) : FoldSuffridgeCoeffMaxConjecture T 1 := by
  refine ⟨isExactFoldSymmetricSchlicht_foldSuffridge_one T, fun _ hP _ k ↦ ?_⟩
  rw [eq_X_of_isFoldSymmetricPolynomial_one hP.1, foldSuffridge_one_right, coeff_X]
  split_ifs <;> simp

/-- Unconditional validity of `PaperLib.Polynomial.FoldSuffridgeMaxModulusConjecture` for
$n = 1$. -/
theorem foldSuffridgeMaxModulusConjecture_one (T : ℕ) : FoldSuffridgeMaxModulusConjecture T 1 := by
  refine ⟨isExactFoldSymmetricSchlicht_foldSuffridge_one T, fun _ hP _ hz ↦ ?_⟩
  rw [eq_X_of_isFoldSymmetricPolynomial_one hP.1, foldSuffridge_one_right, aeval_X, eval_X]
  simpa [Metric.mem_closedBall, dist_zero_right] using hz

/-- Unconditional validity of `PaperLib.Polynomial.FoldSuffridgeMinDirRatioConjecture` for
$n = 1$. -/
theorem foldSuffridgeMinDirRatioConjecture_one (T : ℕ) :
    FoldSuffridgeMinDirRatioConjecture T 1 := by
  refine ⟨isExactFoldSymmetricSchlicht_foldSuffridge_one T, fun _ hP ↦ ?_⟩
  rw [eq_X_of_isFoldSymmetricPolynomial_one hP.1, foldSuffridge_one_right]

/-! #### Base case $n = 2$: fold-symmetric binomials $X + a X^{1 + T}$ -/

/-- For $T \ge 1$ and $n = 2$, $S^{(T)}(X) = X + \frac{1}{1 + T} X^{1 + T}$. -/
theorem foldSuffridge_two_right {T : ℕ} (hT : 1 ≤ T) : foldSuffridge T 2 =
    Polynomial.X + Polynomial.C (1 / ((1 + T : ℕ) : ℝ)) * Polynomial.X ^ (1 + T) := by
  rw [foldSuffridge_eq_X_add_sum (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    foldSuffridgeCoeff_top hT (by omega : 1 ≤ 2)]; simp

/-- Every normalized $T$-fold-symmetric polynomial of order $n = 2$ ($T \ge 1$) has the binomial
form $P(X) = X + P_{1 + T} X^{1 + T}$. -/
theorem eq_X_add_C_mul_X_pow_of_isFoldSymmetricPolynomial_two {T : ℕ} (hT : 1 ≤ T) {P : ℝ[X]}
    (hP : IsFoldSymmetricPolynomial T 2 P) :
    P = Polynomial.X + Polynomial.C (P.coeff (1 + T)) * Polynomial.X ^ (1 + T) := by
  ext m; rw [coeff_add, coeff_X, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm1 : m = 1
  · subst hm1; rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero, hP.2.1]
  · rw [ite_eq_right (Ne.symm hm1), zero_add]; by_cases hmT : m = 1 + T
    · subst hmT; simp
    · rw [ite_eq_right hmT]; by_contra hne; rcases hP.2.2.2 m hne with ⟨j, hj2, rfl⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact hm1 (by simp)
      · exact hmT (by simp)

/-- A complex binomial $X + a X^{1 + T}$ ($T \ge 1$) is univalent on $B(0, 1)$ if and only if
$\|a\| \le \frac{1}{1 + T}$. -/
theorem injOn_ball_X_add_C_mul_X_pow_iff {T : ℕ} (hT : 1 ≤ T) (a : ℂ) :
    Set.InjOn (fun z : ℂ ↦ (X + C a * X ^ (1 + T)).eval z) (Metric.ball 0 1) ↔
      ‖a‖ ≤ 1 / ((1 + T : ℕ) : ℝ) := by
  set Q : ℂ[X] := X + C a * X ^ (1 + T)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1Tpos : (0 : ℝ) < ((1 + T : ℕ) : ℝ) := by exact_mod_cast (by omega)
  constructor
  · intro hinj
    by_contra hgt; push Not at hgt
    have hprod_gt : 1 < ((1 + T : ℕ) : ℝ) * ‖a‖ := by
      rw [one_div, inv_lt_iff_one_lt_mul₀ h1Tpos] at hgt; linarith
    set q : ℝ := 1 / (((1 + T : ℕ) : ℝ) * ‖a‖)
    have hq_pos : 0 < q := div_pos one_pos (by linarith)
    set r : ℝ := q ^ (1 / (T : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
    have hr_lt : r < 1 := Real.rpow_lt_one hq_pos.le
      ((div_lt_one (by linarith)).mpr hprod_gt) (div_pos one_pos hTpos)
    have hr_pow : r ^ T = q := by
      rw [← Real.rpow_natCast r T, ← Real.rpow_mul hq_pos.le, one_div_mul_cancel hTpos.ne',
        Real.rpow_one]
    set θ : ℝ := (Real.pi - Complex.arg a) / (T : ℝ)
    set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hu_pow_mul : a * u ^ T = -(‖a‖ : ℂ) := by
      have hTc : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have huT : u ^ T = Complex.exp (((Real.pi - Complex.arg a : ℝ) : ℂ) * Complex.I) := by
        dsimp only [u, θ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp [hTc]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a, huT, mul_assoc, ← Complex.exp_add]
      rw [show (Complex.arg a : ℂ) * Complex.I +
          ((Real.pi - Complex.arg a : ℝ) : ℂ) * Complex.I =
            (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]; ring
    set z : ℂ := (r : ℂ) * u
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hu_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le]; exact hr_lt
    refine TauCeti.deriv_ne_zero_of_injOn Q.differentiable.differentiableOn Metric.isOpen_ball
      hinj hz_ball ?_
    rw [Q.deriv]; dsimp only [Q]
    rw [derivative_add, derivative_X, derivative_C_mul_X_pow, show 1 + T - 1 = T by omega,
      eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X,
      show z ^ T = (q : ℂ) * u ^ T by dsimp only [z]; rw [mul_pow, ← Complex.ofReal_pow, hr_pow],
      show a * ((1 + T : ℕ) : ℂ) * ((q : ℂ) * u ^ T) =
        ((1 + T : ℕ) : ℂ) * (q : ℂ) * (a * u ^ T) by ring, hu_pow_mul]
    dsimp only [q]
    have hden_r : ((1 + T : ℕ) : ℝ) * ‖a‖ ≠ 0 := by linarith
    have hden_c : ((1 : ℂ) + (T : ℂ)) * (‖a‖ : ℂ) ≠ 0 := by
      exact_mod_cast (by simpa [Nat.cast_add] using hden_r)
    push_cast
    rw [mul_one_div, div_mul_eq_mul_div, mul_neg, neg_div, div_self hden_c, add_neg_cancel]
  · intro ha z₁ hz₁ z₂ hz₂ hfeq
    by_contra hne
    have hz₁_lt : ‖z₁‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₁
    have hz₂_lt : ‖z₂‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₂
    have hdiff : (z₁ - z₂) *
        (1 + a * ∑ k ∈ Finset.range (T + 1), z₁ ^ k * z₂ ^ (T - k)) = 0 := by
      have hgeom : z₁ ^ (T + 1) - z₂ ^ (T + 1) =
          (z₁ - z₂) * ∑ k ∈ Finset.range (T + 1), z₁ ^ k * z₂ ^ (T - k) := by
        simpa only [Nat.add_sub_cancel, mul_comm] using (geom_sum₂_mul z₁ z₂ (T + 1)).symm
      have heval : ∀ w : ℂ, Q.eval w = w + a * w ^ (T + 1) := fun w ↦ by
        dsimp only [Q]; rw [add_comm 1 T, eval_add, eval_X, eval_mul, eval_C, eval_pow, eval_X]
      have hsub : Q.eval z₁ - Q.eval z₂ = 0 := sub_eq_zero.mpr hfeq
      rw [heval z₁, heval z₂] at hsub
      linear_combination hsub - a * hgeom
    rcases mul_eq_zero.mp hdiff with hsub0 | hfac0
    · exact hne (sub_eq_zero.mp hsub0)
    · have hsum_lt :
          ‖∑ k ∈ Finset.range (T + 1), z₁ ^ k * z₂ ^ (T - k)‖ < ((1 + T : ℕ) : ℝ) := by
        refine (norm_sum_le _ _).trans_lt ?_
        have hterm_le : ∀ k ∈ Finset.range (T + 1), ‖z₁ ^ k * z₂ ^ (T - k)‖ ≤ 1 := fun k _ ↦ by
          rw [norm_mul, norm_pow, norm_pow]
          exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
            (pow_le_one₀ (norm_nonneg _) hz₂_lt.le)).trans (pow_le_one₀ (norm_nonneg _) hz₁_lt.le)
        have htop_lt : ‖z₁ ^ T * z₂ ^ (T - T)‖ < 1 := by
          rw [Nat.sub_self, pow_zero, mul_one, norm_pow]
          exact pow_lt_one₀ (norm_nonneg _) hz₁_lt (by omega : T ≠ 0)
        calc ∑ k ∈ Finset.range (T + 1), ‖z₁ ^ k * z₂ ^ (T - k)‖
          _ < ∑ _k ∈ Finset.range (T + 1), (1 : ℝ) :=
              Finset.sum_lt_sum hterm_le ⟨T, Finset.mem_range.mpr (Nat.lt_succ_self T), htop_lt⟩
          _ = ((1 + T : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, add_comm]
      have hmul_lt : ‖a * ∑ k ∈ Finset.range (T + 1), z₁ ^ k * z₂ ^ (T - k)‖ < 1 := by
        rw [norm_mul]
        calc ‖a‖ * ‖∑ k ∈ Finset.range (T + 1), z₁ ^ k * z₂ ^ (T - k)‖
          _ ≤ (1 / ((1 + T : ℕ) : ℝ)) *
                ‖∑ k ∈ Finset.range (T + 1), z₁ ^ k * z₂ ^ (T - k)‖ :=
              mul_le_mul_of_nonneg_right ha (norm_nonneg _)
          _ < (1 / ((1 + T : ℕ) : ℝ)) * ((1 + T : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr h1Tpos)
          _ = 1 := one_div_mul_cancel h1Tpos.ne'
      have hnorm1 : ‖a * ∑ k ∈ Finset.range (T + 1), z₁ ^ k * z₂ ^ (T - k)‖ = 1 := by
        rw [eq_neg_of_add_eq_zero_right hfac0, norm_neg, norm_one]
      linarith

/-- Sharp binomial coefficient bound: $|P_{1 + T}| \le \frac{1}{1 + T}$ for
$P \in \mathcal{S}_{1 + T}^T$ ($T \ge 1$). -/
theorem abs_coeff_le_of_isFoldSymmetricSchlicht_two {T : ℕ} (hT : 1 ≤ T) {P : ℝ[X]}
    (hP : IsFoldSymmetricSchlicht T 2 P) : |P.coeff (1 + T)| ≤ 1 / ((1 + T : ℕ) : ℝ) := by
  set a : ℝ := P.coeff (1 + T)
  have hPeq : P = Polynomial.X + Polynomial.C a * Polynomial.X ^ (1 + T) :=
    eq_X_add_C_mul_X_pow_of_isFoldSymmetricPolynomial_two hT hP.1
  have hinj : Set.InjOn
      (fun z : ℂ ↦ (X + C (a : ℂ) * X ^ (1 + T)).eval z) (Metric.ball 0 1) := by
    refine hP.2.injOn.congr fun z _ ↦ ?_
    dsimp only
    rw [hPeq, map_add, aeval_X, map_mul, aeval_C, map_pow, aeval_X, coe_algebraMap_real,
      eval_add, eval_X, eval_mul, eval_C, eval_pow, eval_X]
  have hnorm := (injOn_ball_X_add_C_mul_X_pow_iff hT (a : ℂ)).mp hinj
  simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm

/-- Complete characterization of $\mathcal{S}_{1 + T}^T$: a real polynomial lies in
$\mathcal{S}_{1 + T}^T$ ($T \ge 1$) if and only if $P = X + a X^{1 + T}$ with
$a \in \bigl[-\frac{1}{1 + T}, \frac{1}{1 + T}\bigr]$. -/
theorem isFoldSymmetricSchlicht_two_iff {T : ℕ} (hT : 1 ≤ T) {P : ℝ[X]} :
    IsFoldSymmetricSchlicht T 2 P ↔
      ∃ a ∈ Set.Icc (-(1 / ((1 + T : ℕ) : ℝ))) (1 / ((1 + T : ℕ) : ℝ)),
        P = Polynomial.X + Polynomial.C a * Polynomial.X ^ (1 + T) := by
  constructor
  · intro hP
    exact ⟨P.coeff (1 + T), abs_le.mp (abs_coeff_le_of_isFoldSymmetricSchlicht_two hT hP),
      eq_X_add_C_mul_X_pow_of_isFoldSymmetricPolynomial_two hT hP.1⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [coeff_add, coeff_X_zero, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero,
        add_zero]
    · rw [coeff_add, coeff_X_one, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero,
        add_zero]
    · rw [show 1 + (2 - 1) * T = 1 + T by simp]
      exact (natDegree_add_le _ _).trans
        (max_le (natDegree_X_le.trans (by omega)) (natDegree_C_mul_X_pow_le _ _))
    · intro m hm
      rw [coeff_add, coeff_X, coeff_C_mul, coeff_X_pow] at hm
      by_cases hm1 : m = 1
      · exact ⟨0, by omega, by omega⟩
      · by_cases hmT : m = 1 + T
        · exact ⟨1, by omega, by omega⟩
        · rw [ite_eq_right (Ne.symm hm1), ite_eq_right hmT, mul_zero, add_zero] at hm
          exact False.elim (hm rfl)
    · rw [Complex.isSchlicht_iff]
      refine ⟨(Polynomial.X + Polynomial.C a * Polynomial.X ^ (1 + T)).differentiableOn_aeval,
        ?_, ?_, ?_⟩
      · have hinj : Set.InjOn
            (fun z : ℂ ↦ (X + C (a : ℂ) * X ^ (1 + T)).eval z) (Metric.ball 0 1) := by
          rw [injOn_ball_X_add_C_mul_X_pow_iff hT, Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr ha
        refine hinj.congr fun z _ ↦ ?_
        dsimp only
        rw [eval_add, eval_X, eval_mul, eval_C, eval_pow, eval_X, map_add, aeval_X, map_mul,
          aeval_C, map_pow, aeval_X, coe_algebraMap_real]
      · simp [zero_pow (by omega : 1 + T ≠ 0)]
      · rw [Polynomial.deriv_aeval, derivative_add, derivative_X, derivative_C_mul_X_pow,
          show 1 + T - 1 = T by omega, map_add, map_one, map_mul, aeval_C, map_pow, aeval_X,
          zero_pow (by omega), mul_zero, add_zero]

/-- Unconditional validity of `PaperLib.Polynomial.FoldSuffridgeUnivalentConjecture` ($n = 2$,
$T \ge 1$). -/
theorem foldSuffridgeUnivalentConjecture_two {T : ℕ} (hT : 1 ≤ T) :
    FoldSuffridgeUnivalentConjecture T 2 := by
  have hc_nonneg : 0 ≤ 1 / ((1 + T : ℕ) : ℝ) := by positivity
  have hS : IsFoldSymmetricSchlicht T 2 (foldSuffridge T 2) :=
    (isFoldSymmetricSchlicht_two_iff hT).mpr
      ⟨1 / ((1 + T : ℕ) : ℝ), ⟨by linarith, le_rfl⟩, foldSuffridge_two_right hT⟩
  exact hS.2

private lemma isExactFoldSymmetricSchlicht_foldSuffridge_two {T : ℕ} (hT : 1 ≤ T) :
    IsExactFoldSymmetricSchlicht T 2 (foldSuffridge T 2) :=
  ⟨⟨isFoldSymmetricPolynomial_foldSuffridge hT (by omega),
    foldSuffridgeUnivalentConjecture_two hT⟩, natDegree_foldSuffridge hT (by omega)⟩

/-- Unconditional validity of `PaperLib.Polynomial.FoldSuffridgeQuasiExtremalConjecture` ($n = 2$,
$T \ge 1$). -/
theorem foldSuffridgeQuasiExtremalConjecture_two {T : ℕ} (hT : 1 ≤ T) :
    FoldSuffridgeQuasiExtremalConjecture T 2 := by
  refine ⟨foldSuffridgeUnivalentConjecture_two hT, fun z hz ↦ ?_⟩
  rw [foldSuffridge_two_right hT, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, derivative_add, derivative_X, derivative_C_mul_X_pow,
    show 1 + T - 1 = T by omega, IsRoot.def, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X,
    coe_algebraMap_real] at hz
  have h1Tr : ((1 + T : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : (1 + T : ℕ) ≠ 0)
  have hcancel : (((1 / ((1 + T : ℕ) : ℝ) : ℝ) : ℂ) * ((1 + T : ℕ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, one_div_mul_cancel h1Tr, Complex.ofReal_one]
  have hz_eq : (1 : ℂ) + z ^ T = 0 := by rwa [hcancel, one_mul] at hz
  have hz_pow : ‖z‖ ^ T = 1 := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_right hz_eq, norm_neg, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega : T ≠ 0)).mp hz_pow

/-- Unconditional validity of `PaperLib.Polynomial.FoldSuffridgeCoeffMaxConjecture` ($n = 2$,
$T \ge 1$). -/
theorem foldSuffridgeCoeffMaxConjecture_two {T : ℕ} (hT : 1 ≤ T) :
    FoldSuffridgeCoeffMaxConjecture T 2 := by
  refine ⟨isExactFoldSymmetricSchlicht_foldSuffridge_two hT, fun P hP hlead k ↦ ?_⟩
  rw [show 1 + (2 - 1) * T = 1 + T by simp] at hlead
  rw [eq_X_add_C_mul_X_pow_of_isFoldSymmetricPolynomial_two hT hP.1, hlead,
    ← foldSuffridge_two_right hT, coeff_foldSuffridge hT]; split_ifs with hk
  · by_cases hle : (k - 1) / T + 1 ≤ 2
    · exact (abs_of_pos (foldSuffridgeCoeff_pos hT (Nat.succ_pos _) hle)).le
    · rw [foldSuffridgeCoeff, ite_eq_right (fun h ↦ hle h.2), abs_zero]
  · simp

/-- Exact boundary evaluation $S_2^{(T)}(1) = \frac{2 + T}{1 + T}$ for $T \ge 1$. -/
theorem eval_one_foldSuffridge_two_right {T : ℕ} (hT : 1 ≤ T) :
    (foldSuffridge T 2).eval 1 = (2 + (T : ℝ)) / (1 + (T : ℝ)) := by
  have hden : 1 + (T : ℝ) ≠ 0 := by positivity
  rw [foldSuffridge_two_right hT, eval_add, eval_X, eval_mul, eval_C, eval_pow, eval_X, one_pow,
    mul_one]
  push_cast; field_simp [hden]; ring

/-- Validity of `PaperLib.Polynomial.FoldSuffridgeMaxModulusConjecture` ($n = 2$, $T \ge 1$). -/
theorem foldSuffridgeMaxModulusConjecture_two {T : ℕ} (hT : 1 ≤ T) :
    FoldSuffridgeMaxModulusConjecture T 2 := by
  refine ⟨isExactFoldSymmetricSchlicht_foldSuffridge_two hT, fun P hP z hz ↦ ?_⟩
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have ha := abs_coeff_le_of_isFoldSymmetricSchlicht_two hT hP
  rw [eq_X_add_C_mul_X_pow_of_isFoldSymmetricPolynomial_two hT hP.1, foldSuffridge_two_right hT,
    map_add, aeval_X, map_mul, aeval_C, map_pow, aeval_X, eval_add, eval_mul, eval_C, eval_pow,
    eval_X, one_pow, mul_one, coe_algebraMap_real]
  refine (norm_add_le z _).trans (add_le_add hz1 ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz1)).trans ha

private lemma inv_eval_one_mul_norm_aeval_binom {T : ℕ} (hT : 1 ≤ T) {b : ℝ} (hb_lt : b < 1) :
    (1 / (Polynomial.X + Polynomial.C b * Polynomial.X ^ (1 + T)).eval 1) *
        ‖(Polynomial.X + Polynomial.C b * Polynomial.X ^ (1 + T)).aeval
          (Complex.exp (Complex.I * (Real.pi / (T : ℝ))))‖ =
      (1 - b) / (1 + b) := by
  set w : ℂ := Complex.exp (Complex.I * (Real.pi / (T : ℝ)))
  have hw_pow : w ^ (1 + T) = -w := by
    rw [add_comm 1 T, pow_succ', mul_comm w, exp_I_mul_pi_div_pow hT, neg_one_mul]
  rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, map_add, aeval_X, map_mul,
    aeval_C, map_pow, aeval_X, hw_pow, coe_algebraMap_real,
    show w + (b : ℂ) * -w = w * ((1 - b : ℝ) : ℂ) by push_cast; ring, norm_mul,
    norm_exp_I_mul_pi_div T, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ 1 - b), one_div_mul_eq_div]

/-- Exact directional modulus ratio $\frac{1}{S_2^{(T)}(1)} |S_2^{(T)}(e^{i\pi / T})| =
\frac{T}{2 + T}$ for $T \ge 1$. -/
theorem inv_eval_one_mul_norm_aeval_foldSuffridge_two {T : ℕ} (hT : 1 ≤ T) :
    (1 / (foldSuffridge T 2).eval 1) *
        ‖(foldSuffridge T 2).aeval (Complex.exp (Complex.I * (Real.pi / (T : ℝ))))‖ =
      (T : ℝ) / (2 + (T : ℝ)) := by
  have hc_lt : 1 / ((1 + T : ℕ) : ℝ) < 1 :=
    (div_lt_one (by exact_mod_cast (by omega : 0 < 1 + T))).mpr (by exact_mod_cast (by omega))
  rw [foldSuffridge_two_right hT, inv_eval_one_mul_norm_aeval_binom hT hc_lt]
  have h1T : 1 + (T : ℝ) ≠ 0 := by positivity
  have h2T : 2 + (T : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [h1T, h2T]; ring

/-- Validity of `PaperLib.Polynomial.FoldSuffridgeMinDirRatioConjecture` ($n = 2$, $T \ge 1$). -/
theorem foldSuffridgeMinDirRatioConjecture_two {T : ℕ} (hT : 1 ≤ T) :
    FoldSuffridgeMinDirRatioConjecture T 2 := by
  refine ⟨isExactFoldSymmetricSchlicht_foldSuffridge_two hT, fun P hP ↦ ?_⟩
  set c : ℝ := 1 / ((1 + T : ℕ) : ℝ); set a : ℝ := P.coeff (1 + T)
  have hc_le_half : c ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ 1 + T))
  have ha_bounds : -c ≤ a ∧ a ≤ c := abs_le.mp (abs_coeff_le_of_isFoldSymmetricSchlicht_two hT hP)
  have hS_eq : (1 / (foldSuffridge T 2).eval 1) *
      ‖(foldSuffridge T 2).aeval (Complex.exp (Complex.I * (Real.pi / (T : ℝ))))‖ =
      (1 - c) / (1 + c) := by
    rw [foldSuffridge_two_right hT]; exact inv_eval_one_mul_norm_aeval_binom hT (by linarith)
  have hP_eq : (1 / P.eval 1) *
      ‖P.aeval (Complex.exp (Complex.I * (Real.pi / (T : ℝ))))‖ = (1 - a) / (1 + a) := by
    conv_lhs => rw [eq_X_add_C_mul_X_pow_of_isFoldSymmetricPolynomial_two hT hP.1]
    exact inv_eval_one_mul_norm_aeval_binom hT (by linarith)
  rw [hS_eq, hP_eq, div_le_div_iff₀ (by linarith : 0 < 1 + c) (by linarith : 0 < 1 + a)]; nlinarith

/-- Unique minimizer characterization for the $n = 2$ directional contraction ratio: a polynomial
$P \in \mathcal{S}_{1 + T}^T$ ($T \ge 1$) attains the minimum directional ratio at
$e^{i\pi / T}$ if and only if $P = S_2^{(T)}$. -/
theorem eq_foldSuffridge_two_of_minDirRatio_eq {T : ℕ} (hT : 1 ≤ T) {P : ℝ[X]}
    (hP : IsFoldSymmetricSchlicht T 2 P)
    (heq : (1 / P.eval 1) * ‖P.aeval (Complex.exp (Complex.I * (Real.pi / (T : ℝ))))‖ =
      (1 / (foldSuffridge T 2).eval 1) *
        ‖(foldSuffridge T 2).aeval (Complex.exp (Complex.I * (Real.pi / (T : ℝ))))‖) :
    P = foldSuffridge T 2 := by
  set c : ℝ := 1 / ((1 + T : ℕ) : ℝ); set a : ℝ := P.coeff (1 + T)
  have hc_le_half : c ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ 1 + T))
  have ha_bounds : -c ≤ a ∧ a ≤ c := abs_le.mp (abs_coeff_le_of_isFoldSymmetricSchlicht_two hT hP)
  have hS_eq : (1 / (foldSuffridge T 2).eval 1) *
      ‖(foldSuffridge T 2).aeval (Complex.exp (Complex.I * (Real.pi / (T : ℝ))))‖ =
      (1 - c) / (1 + c) := by
    rw [foldSuffridge_two_right hT]; exact inv_eval_one_mul_norm_aeval_binom hT (by linarith)
  have hP_eq : (1 / P.eval 1) *
      ‖P.aeval (Complex.exp (Complex.I * (Real.pi / (T : ℝ))))‖ = (1 - a) / (1 + a) := by
    conv_lhs => rw [eq_X_add_C_mul_X_pow_of_isFoldSymmetricPolynomial_two hT hP.1]
    exact inv_eval_one_mul_norm_aeval_binom hT (by linarith)
  rw [hP_eq, hS_eq, div_eq_div_iff (by linarith : 1 + a ≠ 0) (by linarith : 1 + c ≠ 0)] at heq
  have hac : a = c := by linarith
  have hPeq : P = Polynomial.X + Polynomial.C a * Polynomial.X ^ (1 + T) :=
    eq_X_add_C_mul_X_pow_of_isFoldSymmetricPolynomial_two hT hP.1
  rw [hPeq, hac, foldSuffridge_two_right hT]

end PaperLib.Polynomial

end
