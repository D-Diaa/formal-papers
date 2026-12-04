module

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality

/-!
# Orthonormal Physicists' Hermite Polynomials, Gauss–Hermite Inversion, and Differentiation Kernel

Develops the orthonormalized (renormalized) physicists' Hermite polynomials
`\tilde{H}_n = (2^n n! \sqrt{\pi})^{-1/2} H_n` in `ℝ[X]`, their normalized three-term
recurrence and lowering derivative formulas, continuous `L²(ℝ, e^{-x^2} dx)` and discrete
Gauss–Hermite orthonormality, exact finite Hermite expansion and nodal-to-modal inversion, and
the Gauss–Hermite spectral differentiation kernel `C_j(v)` recovering derivatives of polynomials
of degree `≤ N` from nodal values at the `N + 1` Gauss–Hermite zeros.

## Main declarations

* `Polynomial.renormHermiteConst`, `Polynomial.renormHermiteConst_def`,
  `Polynomial.renormHermiteConst_pos`, `Polynomial.renormHermiteConst_ne_zero`,
  `Polynomial.renormHermiteConst_sq_inv`, `Polynomial.renormHermiteConst_zero`,
  `Polynomial.renormHermiteConst_one`, `Polynomial.renormHermiteConst_succ`:
  the normalization constant `(2^n n! √π)^{-1/2}` and its positivity, square, and step ratio.
* `Polynomial.renormalizedHermite`, `Polynomial.renormalizedHermite_def`,
  `Polynomial.degree_renormalizedHermite`, `Polynomial.natDegree_renormalizedHermite`,
  `Polynomial.renormalizedHermite_ne_zero`, `Polynomial.renormalizedHermite_zero`,
  `Polynomial.renormalizedHermite_one`, `Polynomial.eval_renormalizedHermite_neg`,
  `Polynomial.renormalizedHermite_add_two`, `Polynomial.renormalizedHermite_succ`,
  `Polynomial.derivative_renormalizedHermite_succ`, `Polynomial.derivative_renormalizedHermite`,
  `Polynomial.integral_renormalizedHermite_mul_exp_neg_sq`:
  the orthonormal physicists' Hermite polynomial `\tilde{H}_n`, its parity, three-term
  recurrences, lowering derivative laws, and `L²(ℝ, e^{-x^2} dx)` orthonormality.
* `Polynomial.hermiteGaussWeight`, `Polynomial.hermiteGaussWeight_def`,
  `Polynomial.hermiteGaussWeight_pos`, `Polynomial.quadrature_exact_hermiteGaussWeight`,
  `Polynomial.sum_hermiteGaussWeight`, `Polynomial.sum_hermiteGaussWeight_mul_renormalizedHermite`:
  Gauss–Hermite Christoffel weights, positivity, degree-`2N - 1` quadrature exactness, total
  weight `√π`, and discrete orthonormality.
* `Polynomial.hermiteCoeff`, `Polynomial.hermiteCoeff_def`,
  `Polynomial.hermiteCoeff_renormalizedHermite`,
  `Polynomial.exists_poly_eq_sum_renormalizedHermite`,
  `Polynomial.poly_eq_sum_hermiteCoeff_mul_renormalizedHermite`,
  `Polynomial.hermiteDiffKernel`, `Polynomial.hermiteDiffKernel_def`,
  `Polynomial.derivative_eval_eq_sum_hermiteDiffKernel`:
  discrete Hermite modal coefficients, exact finite Hermite expansion/inversion for degree `≤ N`,
  and the Gauss–Hermite spectral differentiation kernel `C_j(v)`.
* `Polynomial.hermiteGaussWeight_one`, `Polynomial.hermiteGaussWeight_two`,
  `Polynomial.hermiteDiffKernel_one`, `Polynomial.derivative_eval_eq_sum_hermiteDiffKernel_one`,
  `Polynomial.quadrature_hermiteGaussWeight_one_X_sq_ne`:
  low-degree evaluations (`N = 0` weight `√π`, `N = 1` weights and exact derivative recovery)
  and sharpness of the degree bound showing `X^2` fails 1-point Gauss–Hermite quadrature.
-/

open PaperLib.Polynomial

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

/-! ### Section 1: Normalization Constants and Orthonormal Physicists' Hermite Polynomials -/

section RenormalizedHermite

/-- Normalization factor `(2^n * n! * √π)^(-1/2)` making the physicists' Hermite polynomials
orthonormal in `L²(ℝ, e^{-x^2} dx)`. -/
@[expose] public def renormHermiteConst (n : ℕ) : ℝ :=
  (Real.sqrt (2 ^ n * (n ! : ℝ) * Real.sqrt Real.pi))⁻¹

/-- Definitional expansion of `renormHermiteConst`. -/
public theorem renormHermiteConst_def (n : ℕ) :
    renormHermiteConst n = (Real.sqrt (2 ^ n * (n ! : ℝ) * Real.sqrt Real.pi))⁻¹ := rfl

/-- Positivity of `renormHermiteConst n` for all `n : ℕ`. -/
public theorem renormHermiteConst_pos (n : ℕ) : 0 < renormHermiteConst n := by
  rw [renormHermiteConst_def]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- Nonvanishing of `renormHermiteConst n` for all `n : ℕ`. -/
public theorem renormHermiteConst_ne_zero (n : ℕ) : renormHermiteConst n ≠ 0 :=
  (renormHermiteConst_pos n).ne'

/-- Inverse squared normalization constant `(renormHermiteConst n ^ 2)⁻¹ = 2^n * n! * √π`. -/
public theorem renormHermiteConst_sq_inv (n : ℕ) :
    (renormHermiteConst n ^ 2)⁻¹ = 2 ^ n * (n ! : ℝ) * Real.sqrt Real.pi := by
  have hpi : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg Real.pi
  rw [renormHermiteConst_def, inv_pow, inv_inv, Real.sq_sqrt (by positivity)]

/-- Degree-zero normalization constant `(√(√π))⁻¹`. -/
public theorem renormHermiteConst_zero :
    renormHermiteConst 0 = (Real.sqrt (Real.sqrt Real.pi))⁻¹ := by
  simp [renormHermiteConst_def]

/-- Degree-one normalization constant `(√(2 * √π))⁻¹`. -/
public theorem renormHermiteConst_one :
    renormHermiteConst 1 = (Real.sqrt (2 * Real.sqrt Real.pi))⁻¹ := by
  simp [renormHermiteConst_def]

/-- Step relation for the normalization constant:
`renormHermiteConst (n + 1) = (√(2 * (n + 1)))⁻¹ * renormHermiteConst n`. -/
public theorem renormHermiteConst_succ (n : ℕ) :
    renormHermiteConst (n + 1) = (Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ * renormHermiteConst n := by
  rw [renormHermiteConst_def, renormHermiteConst_def, pow_succ', Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show (2 : ℝ) * 2 ^ n * (((n : ℝ) + 1) * (n ! : ℝ)) * Real.sqrt Real.pi =
      (2 * ((n : ℝ) + 1)) * (2 ^ n * (n ! : ℝ) * Real.sqrt Real.pi) by ring,
    Real.sqrt_mul (by positivity), mul_inv]

/-- The `n`-th orthonormal (renormalized) physicists' Hermite polynomial
`\tilde{H}_n = (2^n n! √π)^{-1/2} H_n` in `ℝ[X]`. -/
@[expose] public def renormalizedHermite (n : ℕ) : ℝ[X] :=
  C (renormHermiteConst n) * physicistsHermiteR n

/-- Definitional expansion of `renormalizedHermite`. -/
public theorem renormalizedHermite_def (n : ℕ) :
    renormalizedHermite n = C (renormHermiteConst n) * physicistsHermiteR n := rfl

/-- Exact degree of `renormalizedHermite n` in `WithBot ℕ`. -/
@[simp]
public theorem degree_renormalizedHermite (n : ℕ) : (renormalizedHermite n).degree = n := by
  rw [renormalizedHermite_def, degree_C_mul (renormHermiteConst_ne_zero n),
    degree_physicistsHermiteR]

/-- Exact natural degree of `renormalizedHermite n`. -/
@[simp]
public theorem natDegree_renormalizedHermite (n : ℕ) : (renormalizedHermite n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_renormalizedHermite n)

/-- Every `renormalizedHermite n` is nonzero. -/
public theorem renormalizedHermite_ne_zero (n : ℕ) : renormalizedHermite n ≠ 0 :=
  (renormalizedHermite n).degree_ne_bot.mp (by simp)

/-- Degree-zero orthonormal Hermite polynomial `\tilde{H}_0 = C (renormHermiteConst 0)`. -/
@[simp]
public theorem renormalizedHermite_zero : renormalizedHermite 0 = C (renormHermiteConst 0) := by
  rw [renormalizedHermite_def, physicistsHermiteR_zero, mul_one]

/-- Degree-one orthonormal Hermite polynomial `\tilde{H}_1 = √(2 / √π) * X`. -/
public theorem renormalizedHermite_one :
    renormalizedHermite 1 = C (Real.sqrt (2 / Real.sqrt Real.pi)) * X := by
  rw [renormalizedHermite_def, physicistsHermiteR_one, renormHermiteConst_one,
    ← mul_assoc, ← C_ofNat, ← C_mul]
  congr 2
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hpi : 0 < Real.sqrt (Real.sqrt Real.pi) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two, mul_inv]
  field_simp [h2.ne', hpi.ne']
  exact (Real.sq_sqrt zero_le_two).symm

/-- Parity of `renormalizedHermite`: `\tilde{H}_n(-x) = (-1)^n * \tilde{H}_n(x)`. -/
public theorem eval_renormalizedHermite_neg (n : ℕ) (x : ℝ) :
    (renormalizedHermite n).eval (-x) = (-1 : ℝ) ^ n * (renormalizedHermite n).eval x := by
  simp only [renormalizedHermite_def, eval_mul, eval_C, eval_physicistsHermiteR,
    physicistsHermite_aeval_neg]
  ring

private lemma physicistsHermiteR_add_two (n : ℕ) :
    physicistsHermiteR (n + 2) =
      2 * X * physicistsHermiteR (n + 1) - C (2 * ((n : ℝ) + 1)) * physicistsHermiteR n := by
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_C, eval_physicistsHermiteR]
  exact aeval_physicistsHermite_add_two n x

/-- Three-term recurrence for `renormalizedHermite` at `n + 2`:
`\tilde{H}_{n+2} = √(2 / (n + 2)) * X * \tilde{H}_{n+1} - √((n + 1) / (n + 2)) * \tilde{H}_n`. -/
public theorem renormalizedHermite_add_two (n : ℕ) :
    renormalizedHermite (n + 2) =
      C (Real.sqrt (2 / ((n : ℝ) + 2))) * X * renormalizedHermite (n + 1) -
        C (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2))) * renormalizedHermite n := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hs1 : 0 < Real.sqrt (2 * ((n : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (2 * ((n : ℝ) + 2)) := Real.sqrt_pos.mpr (by positivity)
  have hc1 : 2 * renormHermiteConst (n + 2) =
      Real.sqrt (2 / ((n : ℝ) + 2)) * renormHermiteConst (n + 1) := by
    rw [renormHermiteConst_succ (n + 1),
      show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
    have hmul : Real.sqrt (2 / ((n : ℝ) + 2)) * Real.sqrt (2 * ((n : ℝ) + 2)) = 2 := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 / ((n : ℝ) + 2) * (2 * ((n : ℝ) + 2)) = 2 ^ 2 by field_simp [hn2.ne'],
        Real.sqrt_sq zero_le_two]
    rw [← mul_assoc]; congr 1; exact (eq_mul_inv_iff_mul_eq₀ hs2.ne').mpr hmul |>.symm
  have hc0 : renormHermiteConst (n + 2) * (2 * ((n : ℝ) + 1)) =
      Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) * renormHermiteConst n := by
    rw [renormHermiteConst_succ (n + 1), renormHermiteConst_succ n,
      show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring,
      Real.sqrt_div (by positivity)]
    have hsq : Real.sqrt (2 * ((n : ℝ) + 1)) * Real.sqrt (2 * ((n : ℝ) + 1)) =
        2 * ((n : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
    have hdiv : Real.sqrt (2 * ((n : ℝ) + 1)) / Real.sqrt (2 * ((n : ℝ) + 2)) =
        Real.sqrt ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 2) := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two,
        mul_div_mul_left _ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [← hdiv]
    field_simp [hs1.ne', hs2.ne']
    linear_combination -renormHermiteConst n * hsq
  have hT1 : C (renormHermiteConst (n + 2)) * (2 * X * physicistsHermiteR (n + 1)) =
      C (Real.sqrt (2 / ((n : ℝ) + 2))) * X *
        (C (renormHermiteConst (n + 1)) * physicistsHermiteR (n + 1)) := by
    rw [← C_ofNat,
      show C (renormHermiteConst (n + 2)) * (C 2 * X * physicistsHermiteR (n + 1)) =
          C (2 * renormHermiteConst (n + 2)) * X * physicistsHermiteR (n + 1) by
        rw [C_mul]; ring,
      hc1, C_mul]
    ring
  have hT0 : C (renormHermiteConst (n + 2)) *
        (C (2 * ((n : ℝ) + 1)) * physicistsHermiteR n) =
      C (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2))) *
        (C (renormHermiteConst n) * physicistsHermiteR n) := by
    rw [← mul_assoc, ← C_mul, hc0, C_mul, mul_assoc]
  rw [renormalizedHermite_def (n + 2), physicistsHermiteR_add_two, mul_sub,
    renormalizedHermite_def (n + 1), renormalizedHermite_def n, hT1, hT0]

/-- Index-shifted three-term recurrence for `renormalizedHermite`:
`\tilde{H}_{n+1} = √(2 / (n + 1)) * X * \tilde{H}_n - √(n / (n + 1)) * \tilde{H}_{n-1}`. -/
public theorem renormalizedHermite_succ (n : ℕ) :
    renormalizedHermite (n + 1) =
      C (Real.sqrt (2 / ((n : ℝ) + 1))) * X * renormalizedHermite n -
        C (Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))) * renormalizedHermite (n - 1) := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, div_one, Real.sqrt_zero, C_0, zero_mul,
      sub_zero, renormalizedHermite_zero, renormalizedHermite_one]
    rw [mul_right_comm (C (Real.sqrt 2)) X, ← C_mul]
    congr 2
    rw [renormHermiteConst_zero, Real.sqrt_div zero_le_two, div_eq_mul_inv]
  | succ k =>
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      renormalizedHermite_add_two k

/-- Lowering derivative identity for `renormalizedHermite` at successor indices:
`(\tilde{H}_{n+1})' = √(2 * (n + 1)) * \tilde{H}_n`. -/
public theorem derivative_renormalizedHermite_succ (n : ℕ) :
    (renormalizedHermite (n + 1)).derivative =
      C (Real.sqrt (2 * ((n : ℝ) + 1))) * renormalizedHermite n := by
  have hs : 0 < Real.sqrt (2 * ((n : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (2 * ((n : ℝ) + 1)) * Real.sqrt (2 * ((n : ℝ) + 1)) =
      2 * ((n : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
  rw [renormalizedHermite_def, derivative_C_mul, derivative_physicistsHermiteR_succ,
    renormalizedHermite_def, renormHermiteConst_succ, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  field_simp [hs.ne']
  linear_combination renormHermiteConst n * hsq.symm

/-- Lowering derivative identity for `renormalizedHermite`:
`(\tilde{H}_n)' = √(2 * n) * \tilde{H}_{n-1}` (vanishing at `n = 0`). -/
@[simp]
public theorem derivative_renormalizedHermite (n : ℕ) :
    (renormalizedHermite n).derivative =
      C (Real.sqrt (2 * (n : ℝ))) * renormalizedHermite (n - 1) := by
  cases n with
  | zero => simp
  | succ k => simpa [Nat.cast_add, Nat.cast_one] using derivative_renormalizedHermite_succ k

/-- **Orthonormality of `renormalizedHermite`** in `L²(ℝ, e^{-x^2} dx)`. -/
public theorem integral_renormalizedHermite_mul_exp_neg_sq (m n : ℕ) :
    ∫ x : ℝ, (renormalizedHermite m).eval x * (renormalizedHermite n).eval x *
        Real.exp (-x ^ 2) =
      if m = n then 1 else 0 := by
  rw [show (fun x : ℝ ↦ (renormalizedHermite m).eval x * (renormalizedHermite n).eval x *
        Real.exp (-x ^ 2)) =
      fun x : ℝ ↦ (renormHermiteConst m * renormHermiteConst n) *
        ((physicistsHermiteR m).eval x * (physicistsHermiteR n).eval x * Real.exp (-x ^ 2)) by
      ext x; simp only [renormalizedHermite_def, eval_mul, eval_C]; ring,
    integral_const_mul, integral_physicistsHermiteR_mul_exp_neg_sq m n]
  split_ifs with hmn
  · subst hmn
    rw [← sq, ← renormHermiteConst_sq_inv m,
      mul_inv_cancel₀ (pow_ne_zero 2 (renormHermiteConst_ne_zero m))]
  · rw [mul_zero]

end RenormalizedHermite

/-! ### Section 2: Gauss–Hermite Quadrature Weights and Discrete Orthonormality -/

section GaussHermiteQuadrature

private lemma exists_sum_C_mul_of_degree_lt {P : ℕ → ℝ[X]} {M : ℕ}
    (hdeg : ∀ k < M, (P k).degree = k) :
    ∀ {f : ℝ[X]}, f.degree < M → ∃ α : ℕ → ℝ, f = ∑ k ∈ range M, C (α k) * P k := by
  induction M with
  | zero =>
    intro f hf
    refine ⟨fun _ ↦ 0, ?_⟩
    by_contra hne
    rw [sum_range_zero] at hne
    rw [degree_eq_natDegree hne] at hf
    exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hf)
  | succ m ih =>
    intro f hf
    have hPm : (P m).degree = m := hdeg m (Nat.lt_succ_self m)
    have hPm_ne : P m ≠ 0 := degree_ne_bot.mp (by rw [hPm]; exact WithBot.coe_ne_bot)
    let c : ℝ := f.coeff m / (P m).leadingCoeff
    let g : ℝ[X] := f - C c * P m
    have hg_deg : g.degree < m := by
      by_contra hge
      push Not at hge
      have hg0 : g ≠ 0 := degree_ne_bot.mp (ne_of_gt ((WithBot.bot_lt_coe m).trans_le hge))
      have hk : m ≤ g.natDegree := by rw [degree_eq_natDegree hg0] at hge; exact_mod_cast hge
      refine leadingCoeff_ne_zero.mpr hg0 ?_
      rw [leadingCoeff]
      rcases eq_or_lt_of_le hk with heq | hgt
      · dsimp only [g, c]
        rw [← heq, coeff_sub, coeff_C_mul, show (P m).coeff m = (P m).leadingCoeff by
            rw [leadingCoeff, natDegree_eq_of_degree_eq_some hPm],
          div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hPm_ne), sub_self]
      · dsimp only [g]
        rw [coeff_sub, coeff_C_mul,
          coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast hgt)),
          coeff_eq_zero_of_degree_lt (by rw [hPm]; exact_mod_cast hgt), mul_zero, sub_zero]
    obtain ⟨α, hα⟩ := ih (fun k hk ↦ hdeg k (Nat.lt_succ_of_lt hk)) hg_deg
    refine ⟨fun k ↦ if k < m then α k else c, ?_⟩
    rw [sum_range_succ]
    dsimp only
    rw [ite_eq_right (lt_irrefl m), show ∑ k ∈ range m, C (if k < m then α k else c) * P k = g by
      rw [hα]; exact sum_congr rfl fun k hk ↦ by rw [ite_eq_left (mem_range.mp hk)]]
    exact (sub_add_cancel f (C c * P m)).symm

private lemma physicistsHermiteR_eq_C_mul_nodal (N : ℕ) :
    physicistsHermiteR N = C ((2 : ℝ) ^ N) * Lagrange.nodal Finset.univ (hermiteZero N) := by
  have hfac := (splits_physicistsHermiteR N).eq_prod_roots
  rw [leadingCoeff_physicistsHermiteR] at hfac
  have hval : (physicistsHermiteR N).roots.toFinset.val = (physicistsHermiteR N).roots :=
    Multiset.dedup_eq_self.mpr (nodup_roots_physicistsHermiteR N)
  have hset : (physicistsHermiteR N).roots.toFinset = Finset.univ.image (hermiteZero N) := by
    ext x
    simp only [Multiset.mem_toFinset, mem_roots_physicistsHermiteR_iff_exists_hermiteZero,
      mem_image, mem_univ, true_and]
  rw [hfac, ← hval]
  congr 1
  change (physicistsHermiteR N).roots.toFinset.prod (fun a ↦ X - C a) = _
  rw [hset, prod_image fun i _ j _ hij ↦ (strictMono_hermiteZero N).injective hij, Lagrange.nodal]

private lemma hermiteIntegralLinearMap_physicistsHermiteR_mul_eq_zero {N : ℕ} {Q : ℝ[X]}
    (hQ : Q.degree < N) :
    hermiteIntegralLinearMap (physicistsHermiteR N * Q) = 0 := by
  obtain ⟨α, hα⟩ := exists_sum_C_mul_of_degree_lt (fun k _ ↦ degree_physicistsHermiteR k) hQ
  rw [hα, mul_sum, map_sum]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [show physicistsHermiteR N * (C (α k) * physicistsHermiteR k) =
        α k • (physicistsHermiteR N * physicistsHermiteR k) by rw [smul_eq_C_mul]; ring,
    map_smul, smul_eq_mul, hermiteIntegralLinearMap_apply]
  simp_rw [eval_mul]
  rw [integral_physicistsHermiteR_mul_exp_neg_sq N k,
    ite_eq_right (Nat.ne_of_gt (mem_range.mp hk)), mul_zero]

private lemma hermiteIntegralLinearMap_sq_pos (q : ℝ[X]) (hq : q ≠ 0) :
    0 < hermiteIntegralLinearMap (q ^ 2) := by
  let M : ℕ := q.natDegree + 1
  have hq_deg : q.degree < M :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self q.natDegree))
  obtain ⟨α, hα⟩ := exists_sum_C_mul_of_degree_lt (fun k _ ↦ degree_renormalizedHermite k) hq_deg
  have hsq : q ^ 2 = ∑ i ∈ range M, ∑ j ∈ range M,
      (α i * α j) • (renormalizedHermite i * renormalizedHermite j) := by
    rw [sq]
    conv_lhs => rw [hα]
    rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_C_mul, C_mul]
    ring
  have hval : hermiteIntegralLinearMap (q ^ 2) = ∑ i ∈ range M, α i ^ 2 := by
    rw [hsq, map_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [map_sum]
    rw [sum_eq_single i (fun j _ hji ↦ by
        rw [map_smul, smul_eq_mul, hermiteIntegralLinearMap_apply]
        simp_rw [eval_mul]
        rw [integral_renormalizedHermite_mul_exp_neg_sq i j, ite_eq_right hji.symm, mul_zero])
      (fun hnot ↦ absurd hi hnot)]
    rw [map_smul, smul_eq_mul, hermiteIntegralLinearMap_apply]
    simp_rw [eval_mul]
    rw [integral_renormalizedHermite_mul_exp_neg_sq i i, ite_eq_left rfl, mul_one, sq]
  rw [hval]
  refine lt_of_le_of_ne (sum_nonneg fun i _ ↦ sq_nonneg (α i)) ?_
  intro hzero
  have hα0 : ∀ i ∈ range M, α i = 0 := fun i hi ↦
    sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (α k)).mp hzero.symm i hi)
  apply hq
  rw [hα]
  exact sum_eq_zero fun i hi ↦ by rw [hα0 i hi, C_0, zero_mul]

/-- The `j`-th Gauss–Hermite quadrature weight on the `N` ordered zeros `hermiteZero N` of the
physicists' Hermite polynomial `H_N`. -/
def hermiteGaussWeight (N : ℕ) (j : Fin N) : ℝ :=
  christoffelNumber hermiteIntegralLinearMap (hermiteZero N) j

/-- Definitional characterization of `hermiteGaussWeight`. -/
theorem hermiteGaussWeight_def (N : ℕ) (j : Fin N) :
    hermiteGaussWeight N j = christoffelNumber hermiteIntegralLinearMap (hermiteZero N) j := rfl

/-- Strict positivity of every Gauss–Hermite quadrature weight. -/
theorem hermiteGaussWeight_pos {N : ℕ} (j : Fin N) : 0 < hermiteGaussWeight N j := by
  rw [hermiteGaussWeight_def]
  exact christoffelNumber_pos (pow_ne_zero N two_ne_zero) (strictMono_hermiteZero N).injective
    (physicistsHermiteR_eq_C_mul_nodal N)
    (fun _ hQ ↦ hermiteIntegralLinearMap_physicistsHermiteR_mul_eq_zero hQ)
    hermiteIntegralLinearMap_sq_pos j

/-- **Gauss–Hermite quadrature exactness**: for any `f : ℝ[X]` with `f.degree < 2 * N`, the
Gaussian integral `∫ x, f(x) e^{-x^2} dx` equals the `N`-point Gauss–Hermite sum. -/
theorem quadrature_exact_hermiteGaussWeight {N : ℕ} {f : ℝ[X]} (hf : f.degree < 2 * N) :
    ∫ x : ℝ, f.eval x * Real.exp (-x ^ 2) =
      ∑ j : Fin N, hermiteGaussWeight N j * f.eval (hermiteZero N j) := by
  rw [← hermiteIntegralLinearMap_apply]
  simpa only [hermiteGaussWeight_def] using
    quadrature_exact_of_degree_lt_two_mul (pow_ne_zero N two_ne_zero)
      (strictMono_hermiteZero N).injective (physicistsHermiteR_eq_C_mul_nodal N)
      (fun _ hQ ↦ hermiteIntegralLinearMap_physicistsHermiteR_mul_eq_zero hQ) hf

/-- Total mass of the `N`-point Gauss–Hermite quadrature weights equals `√π` for `0 < N`. -/
theorem sum_hermiteGaussWeight {N : ℕ} (hN : 0 < N) :
    ∑ j : Fin N, hermiteGaussWeight N j = Real.sqrt Real.pi := by
  have hdeg : (1 : ℝ[X]).degree < 2 * N := by
    rw [degree_one]
    exact_mod_cast (by omega : 0 < 2 * N)
  have hquad := quadrature_exact_hermiteGaussWeight hdeg
  have hint : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
    simpa [physicistsHermiteR_zero] using integral_physicistsHermiteR_mul_exp_neg_sq 0 0
  simpa [hint] using hquad.symm

/-- **Discrete orthonormality** of `renormalizedHermite` at the `N` Gauss–Hermite nodes for
degrees `m, n < N`. -/
theorem sum_hermiteGaussWeight_mul_renormalizedHermite {N m n : ℕ} (hm : m < N) (hn : n < N) :
    ∑ j : Fin N, hermiteGaussWeight N j *
        (renormalizedHermite m).eval (hermiteZero N j) *
        (renormalizedHermite n).eval (hermiteZero N j) =
      if m = n then 1 else 0 := by
  have hdeg : (renormalizedHermite m * renormalizedHermite n).degree < 2 * N :=
    (degree_mul_le _ _).trans_lt (by
      rw [degree_renormalizedHermite, degree_renormalizedHermite]
      exact_mod_cast (by omega : m + n < 2 * N))
  have hquad := quadrature_exact_hermiteGaussWeight hdeg
  have hsum : ∑ j : Fin N, hermiteGaussWeight N j *
        (renormalizedHermite m).eval (hermiteZero N j) *
        (renormalizedHermite n).eval (hermiteZero N j) =
      ∫ x : ℝ, (renormalizedHermite m * renormalizedHermite n).eval x * Real.exp (-x ^ 2) := by
    rw [hquad]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul, mul_assoc]
  rw [hsum]
  simpa only [eval_mul] using integral_renormalizedHermite_mul_exp_neg_sq m n

end GaussHermiteQuadrature

/-! ### Section 3: Exact Finite Hermite Inversion and Velocity Differentiation Kernel -/

section ExpansionAndDiffKernel

/-- The `k`-th discrete Gauss–Hermite modal coefficient of `f : ℝ → ℝ` on `N + 1` nodes. -/
def hermiteCoeff (N : ℕ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin (N + 1),
    f (hermiteZero (N + 1) j) *
      (renormalizedHermite k).eval (hermiteZero (N + 1) j) *
      hermiteGaussWeight (N + 1) j

/-- Definitional characterization of `hermiteCoeff`. -/
theorem hermiteCoeff_def (N : ℕ) (f : ℝ → ℝ) (k : ℕ) :
    hermiteCoeff N f k =
      ∑ j : Fin (N + 1),
        f (hermiteZero (N + 1) j) *
          (renormalizedHermite k).eval (hermiteZero (N + 1) j) *
          hermiteGaussWeight (N + 1) j := rfl

/-- Discrete Kronecker-delta extraction: `hermiteCoeff N (\tilde{H}_m).eval k = δ_{m, k}` for
`m ≤ N` and `k ≤ N`. -/
theorem hermiteCoeff_renormalizedHermite {N m k : ℕ} (hm : m ≤ N) (hk : k ≤ N) :
    hermiteCoeff N (renormalizedHermite m).eval k = if m = k then 1 else 0 := by
  rw [hermiteCoeff_def, show ∑ j : Fin (N + 1),
        (renormalizedHermite m).eval (hermiteZero (N + 1) j) *
          (renormalizedHermite k).eval (hermiteZero (N + 1) j) *
          hermiteGaussWeight (N + 1) j =
      ∑ j : Fin (N + 1), hermiteGaussWeight (N + 1) j *
        (renormalizedHermite m).eval (hermiteZero (N + 1) j) *
        (renormalizedHermite k).eval (hermiteZero (N + 1) j) by
    exact sum_congr rfl fun j _ ↦ by ring]
  exact sum_hermiteGaussWeight_mul_renormalizedHermite (by omega) (by omega)

/-- Existence of a finite `renormalizedHermite` expansion for every real polynomial `p` of degree
`≤ N`. -/
theorem exists_poly_eq_sum_renormalizedHermite {N : ℕ} {p : ℝ[X]} (hp : p.degree ≤ N) :
    ∃ c : ℕ → ℝ, p = ∑ k ∈ Finset.range (N + 1), C (c k) * renormalizedHermite k :=
  exists_sum_C_mul_of_degree_lt (fun k _ ↦ degree_renormalizedHermite k)
    (hp.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N)))

/-- **Exact finite Hermite expansion and inversion**: every real polynomial `p` of degree `≤ N` is
reconstructed identically from its `(N + 1)`-point discrete Hermite modal coefficients. -/
theorem poly_eq_sum_hermiteCoeff_mul_renormalizedHermite {N : ℕ} {p : ℝ[X]} (hp : p.degree ≤ N) :
    p = ∑ k ∈ Finset.range (N + 1), C (hermiteCoeff N p.eval k) * renormalizedHermite k := by
  obtain ⟨c, hc⟩ := exists_poly_eq_sum_renormalizedHermite hp
  have hcoeff : ∀ k ∈ Finset.range (N + 1), hermiteCoeff N p.eval k = c k := fun k hk ↦ by
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [hermiteCoeff_def]
    have hexpand : ∀ j : Fin (N + 1),
        p.eval (hermiteZero (N + 1) j) *
            (renormalizedHermite k).eval (hermiteZero (N + 1) j) *
            hermiteGaussWeight (N + 1) j =
          ∑ m ∈ Finset.range (N + 1), c m *
            ((renormalizedHermite m).eval (hermiteZero (N + 1) j) *
              (renormalizedHermite k).eval (hermiteZero (N + 1) j) *
              hermiteGaussWeight (N + 1) j) := fun j ↦ by
      conv_lhs => rw [hc]
      rw [eval_finsetSum, sum_mul, sum_mul]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [eval_mul, eval_C]; ring
    simp_rw [hexpand]
    rw [sum_comm]
    refine (sum_eq_single k (fun m hm hmk ↦ ?_) (fun hk' ↦ absurd hk hk')).trans ?_
    · rw [← mul_sum, ← hermiteCoeff_def N (renormalizedHermite m).eval k,
        hermiteCoeff_renormalizedHermite (Nat.lt_succ_iff.mp (mem_range.mp hm)) hkN,
        ite_eq_right hmk, mul_zero]
    · rw [← mul_sum, ← hermiteCoeff_def N (renormalizedHermite k).eval k,
        hermiteCoeff_renormalizedHermite hkN hkN, ite_eq_left rfl, mul_one]
  conv_lhs => rw [hc]
  exact sum_congr rfl fun k hk ↦ by rw [hcoeff k hk]

/-- The velocity differentiation kernel `C_j(v)` associated with `(N + 1)`-point Gauss–Hermite
quadrature:
`C_j(v) = ∑ k ∈ range (N + 1), √(2k) * \tilde{H}_k(x_j) * \tilde{H}_{k-1}(v) * w_j`. -/
def hermiteDiffKernel (N : ℕ) (j : Fin (N + 1)) (v : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    Real.sqrt (2 * (k : ℝ)) *
      (renormalizedHermite k).eval (hermiteZero (N + 1) j) *
      (renormalizedHermite (k - 1)).eval v *
      hermiteGaussWeight (N + 1) j

/-- Definitional expansion of `hermiteDiffKernel`. -/
theorem hermiteDiffKernel_def (N : ℕ) (j : Fin (N + 1)) (v : ℝ) :
    hermiteDiffKernel N j v =
      ∑ k ∈ Finset.range (N + 1),
        Real.sqrt (2 * (k : ℝ)) *
          (renormalizedHermite k).eval (hermiteZero (N + 1) j) *
          (renormalizedHermite (k - 1)).eval v *
          hermiteGaussWeight (N + 1) j := rfl

/-- **Exact nodal derivative recovery**: for every polynomial `p : ℝ[X]` with `p.degree ≤ N` and
every `v : ℝ`, `p'(v) = ∑ j : Fin (N + 1), p(x_j) * C_j(v)`. -/
theorem derivative_eval_eq_sum_hermiteDiffKernel {N : ℕ} {p : ℝ[X]} (hp : p.degree ≤ N) (v : ℝ) :
    p.derivative.eval v =
      ∑ j : Fin (N + 1), p.eval (hermiteZero (N + 1) j) * hermiteDiffKernel N j v := by
  conv_lhs => rw [poly_eq_sum_hermiteCoeff_mul_renormalizedHermite hp]
  rw [derivative_sum]
  simp_rw [derivative_C_mul, derivative_renormalizedHermite, eval_finsetSum, eval_mul, eval_C,
    hermiteCoeff_def, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hermiteDiffKernel_def, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

end ExpansionAndDiffKernel

/-! ### Section 4: Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness at `N = 0` (`1`-point Gauss–Hermite quadrature): the unique weight equals
`√π`. -/
theorem hermiteGaussWeight_one : hermiteGaussWeight 1 0 = Real.sqrt Real.pi := by
  simpa using sum_hermiteGaussWeight (N := 1) one_pos

/-- Exact closed-form weights for `2`-point Gauss–Hermite quadrature (`N = 1` in `N + 1` nodes):
both weights equal `√π / 2`. -/
theorem hermiteGaussWeight_two (j : Fin 2) :
    hermiteGaussWeight 2 j = Real.sqrt Real.pi / 2 := by
  have hH2 : physicistsHermiteR 2 = 4 * X ^ 2 - 2 := by
    rw [physicistsHermiteR_add_two 0, physicistsHermiteR_one, physicistsHermiteR_zero]
    simp only [Nat.cast_zero, zero_add, mul_one, C_ofNat]; ring
  have hsq : ∀ l : Fin 2, hermiteZero 2 l ^ 2 = 1 / 2 := fun l ↦ by
    have hz := eval_hermiteZero 2 l
    rw [hH2, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_ofNat] at hz
    linarith
  have hd2 : ∀ l : Fin 2,
      ((physicistsHermiteR 2).derivative.eval (hermiteZero 2 l)) ^ 2 = 32 := fun l ↦ by
    rw [derivative_physicistsHermiteR_succ 1, physicistsHermiteR_one, eval_mul, eval_C,
      eval_mul, eval_ofNat, eval_X]
    simp only [Nat.cast_one, one_add_one_eq_two]
    calc (2 * 2 * (2 * hermiteZero 2 l)) ^ 2
        = 64 * hermiteZero 2 l ^ 2 := by ring
      _ = 32 := by rw [hsq l]; norm_num
  have hcw := hermite_christoffelNumber_eq_const_div_sq (N := 2) j
  rw [← hermiteGaussWeight_def] at hcw
  simp only [hd2] at hcw
  rw [Fin.sum_univ_two] at hcw
  rw [hcw]
  ring

/-- Explicit formula for the `N = 1` (`2`-node) velocity differentiation kernel:
`hermiteDiffKernel 1 j v = hermiteZero 2 j`, independent of `v`. -/
theorem hermiteDiffKernel_one (j : Fin 2) (v : ℝ) :
    hermiteDiffKernel 1 j v = hermiteZero 2 j := by
  have hw : hermiteGaussWeight (1 + 1) j = Real.sqrt Real.pi / 2 := hermiteGaussWeight_two j
  have hz : hermiteZero (1 + 1) j = hermiteZero 2 j := rfl
  rw [hermiteDiffKernel_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_mul, zero_add, Nat.cast_one,
    mul_one, Nat.sub_self, renormalizedHermite_zero, renormalizedHermite_one,
    eval_mul, eval_C, eval_X, hw, hz, renormHermiteConst_zero]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsp : 0 < Real.sqrt (Real.sqrt Real.pi) := Real.sqrt_pos.mpr hpi
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rw [Real.sqrt_div zero_le_two]
  field_simp [hpi.ne', hsp.ne', hs2.ne']
  rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hpi.le]
  ring

/-- Positive witness at `N = 1`: exact derivative recovery `∑ j : Fin 2, (a * x_j + b) * C_j(v) = a`
for every affine polynomial `C a * X + C b`. -/
theorem derivative_eval_eq_sum_hermiteDiffKernel_one (a b v : ℝ) :
    ∑ j : Fin 2, (a * hermiteZero 2 j + b) * hermiteDiffKernel 1 j v = a := by
  have hdeg : (C a * X + C b).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
    refine (degree_add_le _ _).trans (max_le ?_ ?_)
    · exact (degree_mul_le _ _).trans ((add_le_add degree_C_le degree_X_le).trans (by simp))
    · exact degree_C_le.trans (WithBot.coe_le_coe.mpr zero_le_one)
  have hrec := derivative_eval_eq_sum_hermiteDiffKernel (N := 1) hdeg v
  have hder : (C a * X + C b).derivative.eval v = a := by simp
  simpa [hder] using hrec.symm

/-- Negative sharpness witness: `X ^ 2` (of degree `2 = 2 * 1`) fails `1`-point Gauss–Hermite
quadrature (`N = 1`), showing the strict degree bound `f.degree < 2 * N` in
`quadrature_exact_hermiteGaussWeight` is sharp. -/
theorem quadrature_hermiteGaussWeight_one_X_sq_ne :
    ∫ x : ℝ, (X ^ 2 : ℝ[X]).eval x * Real.exp (-x ^ 2) ≠
      ∑ j : Fin 1, hermiteGaussWeight 1 j * (X ^ 2 : ℝ[X]).eval (hermiteZero 1 j) := by
  have hdecomp : (X ^ 2 : ℝ[X]) =
      C (1 / 4 : ℝ) * physicistsHermiteR 2 + C (1 / 2 : ℝ) * physicistsHermiteR 0 := by
    refine Polynomial.funext fun x ↦ ?_
    rw [physicistsHermiteR_add_two 0]
    simp only [physicistsHermiteR_one, physicistsHermiteR_zero, Nat.cast_zero, zero_add,
      eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  have hint : ∫ x : ℝ, (X ^ 2 : ℝ[X]).eval x * Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
    rw [← hermiteIntegralLinearMap_apply, hdecomp, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, hermiteIntegralLinearMap_apply,
      hermiteIntegralLinearMap_apply]
    have h02 := integral_physicistsHermiteR_mul_exp_neg_sq 0 2
    have h00 := integral_physicistsHermiteR_mul_exp_neg_sq 0 0
    simp only [physicistsHermiteR_zero, eval_one, one_mul, OfNat.zero_ne_ofNat, ↓reduceIte,
      pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at h02 h00 ⊢
    rw [h02, h00]; ring
  have hquad :
      ∑ j : Fin 1, hermiteGaussWeight 1 j * (X ^ 2 : ℝ[X]).eval (hermiteZero 1 j) = 0 := by
    rw [Fin.sum_univ_one]
    simp only [eval_pow, eval_X, christoffelNumber_hermite_one.1, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
  rw [hint, hquad]
  exact ne_of_gt (div_pos (Real.sqrt_pos.mpr Real.pi_pos) two_pos)

end Witnesses

end Polynomial
