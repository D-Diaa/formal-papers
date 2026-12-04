module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Trigonometric Padé Rational Approximation of the Principal Square Root

This module develops the algebraic structure, partial-fraction decomposition, complex cut-plane
convergence, and Milinazzo–Zala–Brooke branch-cut rotation of the diagonal $[N/N]$ Padé rational
approximants to the principal square root $(1 + z)^{1/2}$:

1. **Trigonometric weights, nodes, rational approximant, and binomial polynomials**: angles
   $\theta_{N,p} = \frac{p\pi}{2N+1}$, weights $a_{N,p} = \frac{2}{2N+1}\sin^2\theta_{N,p} > 0$,
   strictly decreasing nodes $b_{N,p} = \cos^2\theta_{N,p} \in (0, 1) \setminus \{1/2\}$ for
   $1 \le p \le N$, partial-fraction approximants $R_N(z)$ and $R_{N,\mathbb{R}}(x)$, and exact
   degree-$N$ binomial polynomials $P_N(z)$ and $Q_N(z)$.
2. **Binomial decomposition, order-$(2N+1)$ Padé identities, and partial fractions**: odd/even
   binomial identities for $(w + 1)^{2N+1} \mp (w - 1)^{2N+1}$, polynomial Padé order-$(2N+1)$
   identities $Q_N(X^2 - 1) X - P_N(X^2 - 1) = (X - 1)^{2N+1}$ and
   $P_N(X)^2 - (1 + X) Q_N(X)^2 = (-X)^{2N+1}$, nodal factorization
   $Q_N(X) = 2^{2N}\prod_{p=1}^N (1 + b_{N,p} X)$, partial-fraction identity
   $R_N(z) = P_N(z) / Q_N(z)$ away from the poles, and $R_N(-1) = \frac{1}{2N+1}$.
3. **Cayley ratio formula, cut-plane convergence, and branch-cut sharpness**: Cayley ratio
   representation of $R_N(w^2 - 1)$ for $\mathrm{Re}\,w > 0$, pointwise convergence
   $R_N(z) \to (1 + z)^{1/2}$ for $1 + z \in \mathbb{C} \setminus (-\infty, 0]$ or $z = -1$, and
   non-convergence witness at $z = -2$ on the negative real branch cut.
4. **Milinazzo–Zala–Brooke rotated-branch-cut Padé approximation**: complex-rotated coefficients
   $C_0(N,\xi)$, $A_p(N,\xi)$, $B_p(N,\xi)$ and rational approximant $R_{N,\xi}(\zeta)$,
   pole-freeness along $\mathbb{R}$ when $\sin\xi \ne 0$, exact identity
   $R_{N,\xi}(\zeta) = e^{i\xi/2} R_N(e^{-i\xi}(1 + \zeta) - 1)$, whole-line convergence to
   $(1 + u)^{1/2}$ on $\mathbb{R}$ for $\xi \in (0, \pi)$, and lower-bank convergence to
   $-i\sqrt{-1 - u}$ on $(-\infty, -1)$ for $\xi \in (-\pi, 0)$.

## Main declarations

* `Approximation.padeSqrtAngle`, `Approximation.padeSqrtWeight`, `Approximation.padeSqrtNode`,
  `Approximation.padeSqrt`, `Approximation.realPadeSqrt`, `Approximation.padeSqrtNumPoly`,
  `Approximation.padeSqrtDenomPoly`: trigonometric Padé weights and nodes, partial-fraction
  approximants on $\mathbb{C}$ and $\mathbb{R}$, and degree-$N$ binomial polynomials.
* `Approximation.padeSqrtWeight_pos`, `Approximation.padeSqrtNode_pos`,
  `Approximation.padeSqrtNode_lt_one`, `Approximation.padeSqrtNode_strictAntiOn`,
  `Approximation.padeSqrtNode_ne_half`, `Approximation.padeSqrt_ofReal`,
  `Approximation.natDegree_padeSqrtNumPoly`, `Approximation.natDegree_padeSqrtDenomPoly`:
  positivity, strict ordering, non-equality with $1/2$, real-valuedness, off-cut nonvanishing, and
  exact polynomial degrees.
* `Approximation.eval_padeSqrtNumPoly_sq_sub_one`,
  `Approximation.mul_eval_padeSqrtDenomPoly_sq_sub_one`,
  `Approximation.padeSqrtDenomPoly_comp_mul_X_sub_padeSqrtNumPoly`,
  `Approximation.padeSqrtNumPoly_sq_sub_one_add_X_mul_sq`,
  `Approximation.padeSqrtDenomPoly_eq_prod`, `Approximation.padeSqrt_eq_eval_div_eval`,
  `Approximation.padeSqrt_neg_one`, `Approximation.realPadeSqrt_neg_one`: binomial and
  order-$(2N+1)$ Padé identities, nodal denominator factorization, partial-fraction equivalence,
  and branch-point evaluation.
* `Approximation.padeSqrt_sq_sub_one_of_re_pos`, `Approximation.tendsto_padeSqrt_neg_one`,
  `Approximation.tendsto_padeSqrt_of_mem_slitPlane`,
  `Approximation.tendsto_padeSqrt_of_mem_slitPlane_or_eq_neg_one`,
  `Approximation.one_add_padeSqrtNode_mul_neg_two_ne_zero`, `Approximation.im_padeSqrt_neg_two`,
  `Approximation.not_tendsto_padeSqrt_neg_two`: Cayley ratio formula, cut-plane convergence, and
  branch-cut non-convergence witness at $z = -2$.
* `Approximation.rotatedPadeSqrtC0`, `Approximation.rotatedPadeSqrtA`,
  `Approximation.rotatedPadeSqrtB`, `Approximation.rotatedPadeSqrt`,
  `Approximation.one_add_padeSqrtNode_mul_exp_sub_one_ne_zero`,
  `Approximation.one_add_rotatedPadeSqrtB_mul_ofReal_ne_zero`,
  `Approximation.rotatedPadeSqrt_eq_exp_mul_padeSqrt`,
  `Approximation.tendsto_rotatedPadeSqrt_ofReal_of_mem_Ioo`,
  `Approximation.tendsto_rotatedPadeSqrt_ofReal_of_gt_neg_one`,
  `Approximation.tendsto_rotatedPadeSqrt_ofReal_of_neg_Ioo_of_lt_neg_one`: rotated-branch-cut Padé
  coefficients, pole-freeness, exact rotation identity, and real-axis convergence theorems.
-/

@[expose] public section

open scoped Polynomial Topology

namespace Approximation

/-! ### 1. Trigonometric Angles, Weights, Nodes, Rational Approximant, and Binomial Polynomials -/

section Definitions

/-- Trigonometric angle $\theta_{N,p} = \frac{p\pi}{2N+1}$ for the $[N/N]$ Padé square-root
approximant. -/
noncomputable def padeSqrtAngle (N p : ℕ) : ℝ :=
  (p : ℝ) * Real.pi / (2 * (N : ℝ) + 1)

theorem padeSqrtAngle_def (N p : ℕ) :
    padeSqrtAngle N p = (p : ℝ) * Real.pi / (2 * (N : ℝ) + 1) := rfl

@[simp, grind =]
theorem padeSqrtAngle_zero_right (N : ℕ) : padeSqrtAngle N 0 = 0 := by simp [padeSqrtAngle]

/-- Positive quadrature weight $a_{N,p} = \frac{2}{2N+1}\sin^2\theta_{N,p}$ in the partial-fraction
expansion of the $[N/N]$ Padé square-root approximant. -/
noncomputable def padeSqrtWeight (N p : ℕ) : ℝ :=
  2 / (2 * (N : ℝ) + 1) * Real.sin (padeSqrtAngle N p) ^ 2

theorem padeSqrtWeight_def (N p : ℕ) :
    padeSqrtWeight N p = 2 / (2 * (N : ℝ) + 1) * Real.sin (padeSqrtAngle N p) ^ 2 := rfl

@[simp, grind =]
theorem padeSqrtWeight_zero_right (N : ℕ) : padeSqrtWeight N 0 = 0 := by simp [padeSqrtWeight]

/-- Node $b_{N,p} = \cos^2\theta_{N,p}$ in the denominator factors $1 + b_{N,p} z$ of the $[N/N]$
Padé square-root approximant. -/
noncomputable def padeSqrtNode (N p : ℕ) : ℝ :=
  Real.cos (padeSqrtAngle N p) ^ 2

theorem padeSqrtNode_def (N p : ℕ) :
    padeSqrtNode N p = Real.cos (padeSqrtAngle N p) ^ 2 := rfl

@[simp, grind =]
theorem padeSqrtNode_zero_right (N : ℕ) : padeSqrtNode N 0 = 1 := by simp [padeSqrtNode]

/-- Partial-fraction $[N/N]$ Padé rational approximant
$R_N(z) = 1 + \sum_{p=1}^N \frac{a_{N,p} z}{1 + b_{N,p} z}$ to $(1 + z)^{1/2}$ on $\mathbb{C}$. -/
noncomputable def padeSqrt (N : ℕ) (z : ℂ) : ℂ :=
  1 + ∑ p ∈ Finset.Icc 1 N, (padeSqrtWeight N p : ℂ) * z / (1 + (padeSqrtNode N p : ℂ) * z)

theorem padeSqrt_def (N : ℕ) (z : ℂ) :
    padeSqrt N z =
      1 + ∑ p ∈ Finset.Icc 1 N,
        (padeSqrtWeight N p : ℂ) * z / (1 + (padeSqrtNode N p : ℂ) * z) := rfl

@[simp, grind =]
theorem padeSqrt_zero_left (z : ℂ) : padeSqrt 0 z = 1 := by simp [padeSqrt]

@[simp, grind =]
theorem padeSqrt_zero_right (N : ℕ) : padeSqrt N 0 = 1 := by simp [padeSqrt]

/-- Real restriction $R_{N,\mathbb{R}}(x) = 1 + \sum_{p=1}^N \frac{a_{N,p} x}{1 + b_{N,p} x}$ of the
$[N/N]$ Padé square-root approximant on $\mathbb{R}$. -/
noncomputable def realPadeSqrt (N : ℕ) (x : ℝ) : ℝ :=
  1 + ∑ p ∈ Finset.Icc 1 N, padeSqrtWeight N p * x / (1 + padeSqrtNode N p * x)

theorem realPadeSqrt_def (N : ℕ) (x : ℝ) :
    realPadeSqrt N x =
      1 + ∑ p ∈ Finset.Icc 1 N, padeSqrtWeight N p * x / (1 + padeSqrtNode N p * x) := rfl

@[simp, grind =]
theorem realPadeSqrt_zero_left (x : ℝ) : realPadeSqrt 0 x = 1 := by simp [realPadeSqrt]

@[simp, grind =]
theorem realPadeSqrt_zero_right (N : ℕ) : realPadeSqrt N 0 = 1 := by simp [realPadeSqrt]

/-- Compatibility of `Approximation.padeSqrt` with `Approximation.realPadeSqrt` under the canonical
embedding $\mathbb{R} \hookrightarrow \mathbb{C}$. -/
@[simp, grind =]
theorem padeSqrt_ofReal (N : ℕ) (x : ℝ) : padeSqrt N (x : ℂ) = (realPadeSqrt N x : ℂ) := by
  simp [padeSqrt, realPadeSqrt]

/-- Binomial numerator polynomial $P_N(X) = \sum_{r=0}^N \binom{2N+1}{2r} (1 + X)^r$ of the
$[N/N]$ Padé approximant to $(1 + z)^{1/2}$. -/
noncomputable def padeSqrtNumPoly (N : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range (N + 1), Polynomial.C ((2 * N + 1).choose (2 * r) : ℂ) * (1 + Polynomial.X) ^ r

theorem padeSqrtNumPoly_def (N : ℕ) :
    padeSqrtNumPoly N =
      ∑ r ∈ Finset.range (N + 1),
        Polynomial.C ((2 * N + 1).choose (2 * r) : ℂ) * (1 + Polynomial.X) ^ r := rfl

@[simp, grind =]
theorem padeSqrtNumPoly_zero : padeSqrtNumPoly 0 = 1 := by simp [padeSqrtNumPoly]

/-- Binomial denominator polynomial $Q_N(X) = \sum_{r=0}^N \binom{2N+1}{2r+1} (1 + X)^r$ of the
$[N/N]$ Padé approximant to $(1 + z)^{1/2}$. -/
noncomputable def padeSqrtDenomPoly (N : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range (N + 1),
    Polynomial.C ((2 * N + 1).choose (2 * r + 1) : ℂ) * (1 + Polynomial.X) ^ r

theorem padeSqrtDenomPoly_def (N : ℕ) :
    padeSqrtDenomPoly N =
      ∑ r ∈ Finset.range (N + 1),
        Polynomial.C ((2 * N + 1).choose (2 * r + 1) : ℂ) * (1 + Polynomial.X) ^ r := rfl

@[simp, grind =]
theorem padeSqrtDenomPoly_zero : padeSqrtDenomPoly 0 = 1 := by simp [padeSqrtDenomPoly]

end Definitions

/-! ### 2. Node and Weight Properties and Exact Polynomial Degrees -/

section NodeProperties

private lemma padeSqrtAngle_pos {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) : 0 < padeSqrtAngle N p := by
  rw [padeSqrtAngle_def]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hp).1
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma padeSqrtAngle_lt_pi_div_two {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    padeSqrtAngle N p < Real.pi / 2 := by
  rw [padeSqrtAngle_def, div_lt_div_iff₀ (by positivity) two_pos]
  have hpN : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hp).2
  nlinarith [Real.pi_pos]

private lemma sin_padeSqrtAngle_pos {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    0 < Real.sin (padeSqrtAngle N p) :=
  Real.sin_pos_of_pos_of_lt_pi (padeSqrtAngle_pos hp)
    ((padeSqrtAngle_lt_pi_div_two hp).trans (half_lt_self Real.pi_pos))

private lemma cos_padeSqrtAngle_pos {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    0 < Real.cos (padeSqrtAngle N p) :=
  Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)).trans (padeSqrtAngle_pos hp),
      padeSqrtAngle_lt_pi_div_two hp⟩

/-- Strict positivity $a_{N,p} > 0$ of the Padé weights for $1 \le p \le N$. -/
theorem padeSqrtWeight_pos {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) : 0 < padeSqrtWeight N p := by
  rw [padeSqrtWeight_def]
  have hsin : 0 < Real.sin (padeSqrtAngle N p) := sin_padeSqrtAngle_pos hp
  positivity

/-- Strict positivity $b_{N,p} > 0$ of the Padé nodes for $1 \le p \le N$. -/
theorem padeSqrtNode_pos {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) : 0 < padeSqrtNode N p := by
  rw [padeSqrtNode_def]
  exact sq_pos_of_pos (cos_padeSqrtAngle_pos hp)

/-- Strict upper bound $b_{N,p} < 1$ on the Padé nodes for $1 \le p \le N$. -/
theorem padeSqrtNode_lt_one {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) : padeSqrtNode N p < 1 := by
  rw [padeSqrtNode_def]
  have hθ0 : 0 < padeSqrtAngle N p := padeSqrtAngle_pos hp
  have hθpi : padeSqrtAngle N p ≤ Real.pi :=
    (padeSqrtAngle_lt_pi_div_two hp).le.trans (half_le_self Real.pi_pos.le)
  have hcos_lt : Real.cos (padeSqrtAngle N p) < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ0.le, hθpi⟩ hθ0
  nlinarith [cos_padeSqrtAngle_pos hp]

/-- Strict decreasing monotonicity $b_{N,q} < b_{N,p}$ of the Padé nodes for $1 \le p < q \le N$. -/
theorem padeSqrtNode_strictAntiOn {N p q : ℕ} (hp : p ∈ Finset.Icc 1 N) (hq : q ∈ Finset.Icc 1 N)
    (hpq : p < q) : padeSqrtNode N q < padeSqrtNode N p := by
  rw [padeSqrtNode_def, padeSqrtNode_def]
  have hlt_angle : padeSqrtAngle N p < padeSqrtAngle N q := by
    rw [padeSqrtAngle_def, padeSqrtAngle_def, div_lt_div_iff_of_pos_right (by positivity)]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hpq) Real.pi_pos
  have hp_mem : padeSqrtAngle N p ∈ Set.Icc 0 Real.pi :=
    ⟨(padeSqrtAngle_pos hp).le,
      (padeSqrtAngle_lt_pi_div_two hp).le.trans (half_le_self Real.pi_pos.le)⟩
  have hq_mem : padeSqrtAngle N q ∈ Set.Icc 0 Real.pi :=
    ⟨(padeSqrtAngle_pos hq).le,
      (padeSqrtAngle_lt_pi_div_two hq).le.trans (half_le_self Real.pi_pos.le)⟩
  have hcos_lt : Real.cos (padeSqrtAngle N q) < Real.cos (padeSqrtAngle N p) :=
    Real.strictAntiOn_cos hp_mem hq_mem hlt_angle
  nlinarith [cos_padeSqrtAngle_pos hq]

/-- Every Padé node $b_{N,p}$ ($1 \le p \le N$) avoids $1 / 2$ since $2N + 1$ is odd. -/
theorem padeSqrtNode_ne_half {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) : padeSqrtNode N p ≠ 1 / 2 := by
  intro h_eq
  have hcos2 : Real.cos (2 * padeSqrtAngle N p) = Real.cos (Real.pi / 2) := by
    rw [Real.cos_two_mul, ← padeSqrtNode_def, h_eq, Real.cos_pi_div_two]
    ring
  have h2θ : 2 * padeSqrtAngle N p = Real.pi / 2 :=
    Real.strictAntiOn_cos.injOn
      ⟨by linarith [padeSqrtAngle_pos hp], by linarith [padeSqrtAngle_lt_pi_div_two hp]⟩
      ⟨(div_pos Real.pi_pos two_pos).le, half_le_self Real.pi_pos.le⟩ hcos2
  rw [padeSqrtAngle_def] at h2θ
  have hden : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hden, hpi_ne] at h2θ
  have hnat : 4 * p = 2 * N + 1 := by
    exact_mod_cast (show 4 * (p : ℝ) = 2 * (N : ℝ) + 1 by linarith)
  omega

/-- Nonvanishing of $1 + b_{N,p} z$ whenever $1 + z$ lies in the complex slit plane
$\mathbb{C} \setminus (-\infty, 0]$. -/
theorem one_add_padeSqrtNode_mul_ne_zero_of_mem_slitPlane {N p : ℕ} {z : ℂ}
    (hp : p ∈ Finset.Icc 1 N) (hz : 1 + z ∈ Complex.slitPlane) :
    1 + (padeSqrtNode N p : ℂ) * z ≠ 0 := by
  intro h0
  have hb0 : 0 < padeSqrtNode N p := padeSqrtNode_pos hp
  have hb1 : padeSqrtNode N p < 1 := padeSqrtNode_lt_one hp
  have hre : 1 + padeSqrtNode N p * z.re = 0 := by simpa using congrArg Complex.re h0
  have him : padeSqrtNode N p * z.im = 0 := by simpa using congrArg Complex.im h0
  have hzim : z.im = 0 := (mul_eq_zero.mp him).resolve_left hb0.ne'
  rcases Complex.mem_slitPlane_iff.mp hz with hz_re | hz_im
  · simp only [Complex.add_re, Complex.one_re] at hz_re
    nlinarith
  · simp [hzim] at hz_im

/-- Nonvanishing of $1 + b_{N,p} (-1)$ at the branch point $z = -1$ for $1 \le p \le N$. -/
theorem one_add_padeSqrtNode_mul_neg_one_ne_zero {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    1 + (padeSqrtNode N p : ℂ) * (-1 : ℂ) ≠ 0 := by
  intro h0
  have h := congrArg Complex.re h0
  simp at h
  linarith [padeSqrtNode_lt_one hp]

/-- Nonvanishing of $1 + b_{N,p} (-2)$ at the branch-cut point $z = -2$ for $1 \le p \le N$. -/
theorem one_add_padeSqrtNode_mul_neg_two_ne_zero {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    1 + (padeSqrtNode N p : ℂ) * (-2 : ℂ) ≠ 0 := by
  intro h0
  have h := congrArg Complex.re h0
  simp at h
  exact padeSqrtNode_ne_half hp (by linarith)

private lemma natDegree_one_add_X_pow (r : ℕ) :
    ((1 + Polynomial.X : Polynomial ℂ) ^ r).natDegree = r := by
  have h1 : (1 + Polynomial.X : Polynomial ℂ) = Polynomial.X + Polynomial.C 1 := by
    simp [add_comm]
  rw [h1, Polynomial.natDegree_pow_X_add_C]

private lemma natDegree_sum_C_mul_one_add_X_pow (N : ℕ) (c : ℕ → ℂ) (hc : c N ≠ 0) :
    (∑ r ∈ Finset.range (N + 1), Polynomial.C (c r) * (1 + Polynomial.X) ^ r).natDegree = N := by
  rw [Finset.sum_range_succ]
  have htop : (Polynomial.C (c N) * (1 + Polynomial.X) ^ N).natDegree = N := by
    rw [Polynomial.natDegree_C_mul hc, natDegree_one_add_X_pow]
  by_cases hN : N = 0
  · subst hN
    simp
  · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · exact htop
    · rw [htop]
      refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_).trans_lt
        (Nat.sub_one_lt hN)
      rw [Finset.mem_range] at hr
      have hdeg := (Polynomial.natDegree_C_mul_le (c r) ((1 + Polynomial.X) ^ r)).trans_eq
        (natDegree_one_add_X_pow r)
      omega

/-- Exact polynomial degree $\deg P_N = N$ of `Approximation.padeSqrtNumPoly`. -/
@[simp, grind =]
theorem natDegree_padeSqrtNumPoly (N : ℕ) : (padeSqrtNumPoly N).natDegree = N :=
  natDegree_sum_C_mul_one_add_X_pow N _ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

/-- Exact polynomial degree $\deg Q_N = N$ of `Approximation.padeSqrtDenomPoly`. -/
@[simp, grind =]
theorem natDegree_padeSqrtDenomPoly (N : ℕ) : (padeSqrtDenomPoly N).natDegree = N :=
  natDegree_sum_C_mul_one_add_X_pow N _ (by simp)

end NodeProperties

/-! ### 3. Binomial Identities, Padé Order, Nodal Factorization, and Partial Fractions -/

section AlgebraicIdentities

private lemma sum_range_two_mul_add_two {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.range (2 * N + 2), f k =
      (∑ r ∈ Finset.range (N + 1), f (2 * r)) +
        ∑ r ∈ Finset.range (N + 1), f (2 * r + 1) := by
  let sEven : Finset ℕ := (Finset.range (N + 1)).image (fun r ↦ 2 * r)
  let sOdd : Finset ℕ := (Finset.range (N + 1)).image (fun r ↦ 2 * r + 1)
  have hdisj : Disjoint sEven sOdd := by
    rw [Finset.disjoint_left]
    intro k hkE hkO
    rcases Finset.mem_image.mp hkE with ⟨r1, _, rfl⟩
    rcases Finset.mem_image.mp hkO with ⟨r2, _, h_eq⟩
    omega
  have hunion : Finset.range (2 * N + 2) = sEven ∪ sOdd := by
    ext k
    simp only [sEven, sOdd, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
      · exact Or.inl ⟨r, by omega, rfl⟩
      · exact Or.inr ⟨r, by omega, rfl⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> omega
  rw [hunion, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab ↦ by omega),
    Finset.sum_image (fun a _ b _ hab ↦ by omega)]

private lemma add_one_pow_odd_split (N : ℕ) (w : ℂ) :
    (w + 1) ^ (2 * N + 1) =
      (padeSqrtNumPoly N).eval (w ^ 2 - 1) + w * (padeSqrtDenomPoly N).eval (w ^ 2 - 1) := by
  rw [add_pow, sum_range_two_mul_add_two, padeSqrtNumPoly_def, padeSqrtDenomPoly_def]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, mul_comm (w ^ (2 * r)), pow_mul]
    ring
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, mul_comm (w ^ (2 * r + 1)), pow_succ', pow_mul]
    ring

private lemma sub_one_pow_odd_split (N : ℕ) (w : ℂ) :
    (w - 1) ^ (2 * N + 1) =
      -(padeSqrtNumPoly N).eval (w ^ 2 - 1) + w * (padeSqrtDenomPoly N).eval (w ^ 2 - 1) := by
  rw [sub_eq_add_neg w 1, add_pow, sum_range_two_mul_add_two, padeSqrtNumPoly_def,
    padeSqrtDenomPoly_def]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hodd : (-1 : ℂ) ^ (2 * N + 1 - 2 * r) = -1 := by
      rw [show 2 * N + 1 - 2 * r = 2 * (N - r) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
        one_pow, one_mul]
    rw [hodd, pow_mul]
    ring
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have heven : (-1 : ℂ) ^ (2 * N + 1 - (2 * r + 1)) = 1 := by
      rw [show 2 * N + 1 - (2 * r + 1) = 2 * (N - r) by omega, pow_mul, neg_one_sq, one_pow]
    rw [heven, mul_one, pow_succ', pow_mul]
    ring

/-- Even-binomial identity $2 P_N(w^2 - 1) = (w + 1)^{2N+1} - (w - 1)^{2N+1}$. -/
theorem eval_padeSqrtNumPoly_sq_sub_one (N : ℕ) (w : ℂ) :
    2 * (padeSqrtNumPoly N).eval (w ^ 2 - 1) =
      (w + 1) ^ (2 * N + 1) - (w - 1) ^ (2 * N + 1) := by
  rw [add_one_pow_odd_split, sub_one_pow_odd_split]
  ring

/-- Odd-binomial identity $2 w Q_N(w^2 - 1) = (w + 1)^{2N+1} + (w - 1)^{2N+1}$. -/
theorem mul_eval_padeSqrtDenomPoly_sq_sub_one (N : ℕ) (w : ℂ) :
    2 * w * (padeSqrtDenomPoly N).eval (w ^ 2 - 1) =
      (w + 1) ^ (2 * N + 1) + (w - 1) ^ (2 * N + 1) := by
  rw [add_one_pow_odd_split, sub_one_pow_odd_split]
  ring

/-- Polynomial order-$(2N + 1)$ identity in the variable $w$:
$Q_N(X^2 - 1) X - P_N(X^2 - 1) = (X - 1)^{2N+1}$. -/
theorem padeSqrtDenomPoly_comp_mul_X_sub_padeSqrtNumPoly (N : ℕ) :
    (padeSqrtDenomPoly N).comp (Polynomial.X ^ 2 - 1) * Polynomial.X -
        (padeSqrtNumPoly N).comp (Polynomial.X ^ 2 - 1) =
      (Polynomial.X - 1) ^ (2 * N + 1) := by
  apply Polynomial.funext
  intro w
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  linear_combination
    (mul_eval_padeSqrtDenomPoly_sq_sub_one N w - eval_padeSqrtNumPoly_sq_sub_one N w) / 2

private lemma eq_of_eval_sq_sub_one_eq {f g : Polynomial ℂ}
    (h : ∀ w : ℂ, f.eval (w ^ 2 - 1) = g.eval (w ^ 2 - 1)) : f = g := by
  suffices h0 : f - g = 0 from sub_eq_zero.mp h0
  by_contra hne
  have hcomp : (f - g).comp (Polynomial.X ^ 2 - 1) = 0 :=
    Polynomial.funext fun w ↦ by simp [Polynomial.eval_comp, h w]
  have hdeg_quad : (Polynomial.X ^ 2 - 1 : Polynomial ℂ).natDegree = 2 := by
    have h1 : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) = Polynomial.X ^ 2 - Polynomial.C 1 := by simp
    rw [h1, Polynomial.natDegree_X_pow_sub_C]
  by_cases hd : (f - g).natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hcomp hne
    simp only [Polynomial.C_comp] at hcomp
    exact hne hcomp
  · have hdeg := Polynomial.natDegree_comp (p := f - g) (q := Polynomial.X ^ 2 - 1)
    rw [hcomp, hdeg_quad, Polynomial.natDegree_zero] at hdeg
    omega

/-- Quadratic $[N/N]$ Padé order-$(2N + 1)$ identity
$P_N(X)^2 - (1 + X) Q_N(X)^2 = (-X)^{2N+1}$. -/
theorem padeSqrtNumPoly_sq_sub_one_add_X_mul_sq (N : ℕ) :
    padeSqrtNumPoly N ^ 2 - (1 + Polynomial.X) * padeSqrtDenomPoly N ^ 2 =
      (-Polynomial.X) ^ (2 * N + 1) := by
  apply eq_of_eval_sq_sub_one_eq
  intro w
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_neg]
  have hP := eval_padeSqrtNumPoly_sq_sub_one N w
  have hQ := mul_eval_padeSqrtDenomPoly_sq_sub_one N w
  have hneg : (-(w ^ 2 - 1)) ^ (2 * N + 1) = -(w ^ 2 - 1) ^ (2 * N + 1) := by
    rw [neg_pow, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  have hprod : (w + 1) ^ (2 * N + 1) * (w - 1) ^ (2 * N + 1) = (w ^ 2 - 1) ^ (2 * N + 1) := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hneg]
  have hdiff :
      4 * ((padeSqrtNumPoly N).eval (w ^ 2 - 1) ^ 2 -
          (1 + (w ^ 2 - 1)) * (padeSqrtDenomPoly N).eval (w ^ 2 - 1) ^ 2) =
        -4 * (w ^ 2 - 1) ^ (2 * N + 1) := by
    calc
      4 * ((padeSqrtNumPoly N).eval (w ^ 2 - 1) ^ 2 -
          (1 + (w ^ 2 - 1)) * (padeSqrtDenomPoly N).eval (w ^ 2 - 1) ^ 2)
        = (2 * (padeSqrtNumPoly N).eval (w ^ 2 - 1)) ^ 2 -
            (2 * w * (padeSqrtDenomPoly N).eval (w ^ 2 - 1)) ^ 2 := by ring
      _ = -4 * ((w + 1) ^ (2 * N + 1) * (w - 1) ^ (2 * N + 1)) := by rw [hP, hQ]; ring
      _ = -4 * (w ^ 2 - 1) ^ (2 * N + 1) := by rw [hprod]
  linear_combination hdiff / 4

private lemma eval_zero_padeSqrtNumPoly (N : ℕ) :
    (padeSqrtNumPoly N).eval 0 = (2 : ℂ) ^ (2 * N) := by
  have h := eval_padeSqrtNumPoly_sq_sub_one N 1
  norm_num at h
  rw [pow_succ'] at h
  linear_combination h / 2

private lemma eval_zero_padeSqrtDenomPoly (N : ℕ) :
    (padeSqrtDenomPoly N).eval 0 = (2 : ℂ) ^ (2 * N) := by
  have h := mul_eval_padeSqrtDenomPoly_sq_sub_one N 1
  norm_num at h
  rw [pow_succ'] at h
  linear_combination h / 2

private lemma eq_of_natDegree_le_of_eval_zero_and_neg_inv_node {N : ℕ} {f g : Polynomial ℂ}
    (hf : f.natDegree ≤ N) (hg : g.natDegree ≤ N) (h0 : f.eval 0 = g.eval 0)
    (hp : ∀ p ∈ Finset.Icc 1 N,
      f.eval (-1 / (padeSqrtNode N p : ℂ)) = g.eval (-1 / (padeSqrtNode N p : ℂ))) :
    f = g := by
  suffices hsub : f - g = 0 from sub_eq_zero.mp hsub
  by_contra hne
  let zNode : ℕ → ℂ := fun p ↦ -1 / (padeSqrtNode N p : ℂ)
  let S : Finset ℂ := insert 0 ((Finset.Icc 1 N).image zNode)
  have hz_ne_zero : ∀ p ∈ Finset.Icc 1 N, zNode p ≠ 0 := fun p hp_mem ↦
    div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (padeSqrtNode_pos hp_mem).ne')
  have hnot_mem : (0 : ℂ) ∉ (Finset.Icc 1 N).image zNode := by
    rw [Finset.mem_image]
    rintro ⟨p, hp_mem, hp0⟩
    exact hz_ne_zero p hp_mem hp0
  have hinj : Set.InjOn zNode (Finset.Icc 1 N : Set ℕ) := by
    intro p hp_mem q hq_mem hpq
    dsimp [zNode] at hpq
    have hbp : (padeSqrtNode N p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (padeSqrtNode_pos hp_mem).ne'
    have hbq : (padeSqrtNode N q : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (padeSqrtNode_pos hq_mem).ne'
    have hnode_eq_c : (padeSqrtNode N p : ℂ) = (padeSqrtNode N q : ℂ) := by
      field_simp [hbp, hbq] at hpq
      linear_combination hpq
    have hnode_eq : padeSqrtNode N p = padeSqrtNode N q := Complex.ofReal_injective hnode_eq_c
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact absurd hnode_eq (padeSqrtNode_strictAntiOn hp_mem hq_mem hlt).ne'
    · rfl
    · exact absurd hnode_eq (padeSqrtNode_strictAntiOn hq_mem hp_mem hgt).ne
  have hcard : S.card = N + 1 := by
    rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injOn hinj,
      Nat.card_Icc, show N + 1 - 1 = N by omega]
  have hsub_roots : ∀ z ∈ S, z ∈ (f - g).roots := by
    intro z hzS
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    rcases Finset.mem_insert.mp hzS with rfl | hz_im
    · exact h0
    · rcases Finset.mem_image.mp hz_im with ⟨p, hp_mem, rfl⟩
      exact hp p hp_mem
  have hcard_le : S.card ≤ (f - g).roots.toFinset.card :=
    Finset.card_le_card fun z hz ↦ Multiset.mem_toFinset.mpr (hsub_roots z hz)
  have htoFinset_le : (f - g).roots.toFinset.card ≤ (f - g).roots.card :=
    Multiset.toFinset_card_le _
  have hroots_le : (f - g).roots.card ≤ (f - g).natDegree := Polynomial.card_roots' (f - g)
  have hdeg_le : (f - g).natDegree ≤ N :=
    (Polynomial.natDegree_sub_le f g).trans (max_le hf hg)
  omega

private noncomputable def padeSqrtTangentRoot (N p : ℕ) : ℂ :=
  Complex.I * (Real.sin (padeSqrtAngle N p) : ℂ) / (Real.cos (padeSqrtAngle N p) : ℂ)

private lemma padeSqrtTangentRoot_sq_sub_one {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    padeSqrtTangentRoot N p ^ 2 - 1 = -1 / (padeSqrtNode N p : ℂ) := by
  dsimp [padeSqrtTangentRoot]
  rw [padeSqrtNode_def, Complex.ofReal_pow]
  have hcos : (Real.cos (padeSqrtAngle N p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (cos_padeSqrtAngle_pos hp).ne'
  have hsc :
      (Real.sin (padeSqrtAngle N p) : ℂ) ^ 2 + (Real.cos (padeSqrtAngle N p) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (padeSqrtAngle N p)
  field_simp [hcos]
  rw [Complex.I_sq]
  linear_combination -hsc

private lemma padeSqrtTangentRoot_ne_zero {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    padeSqrtTangentRoot N p ≠ 0 :=
  div_ne_zero
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sin_padeSqrtAngle_pos hp).ne'))
    (Complex.ofReal_ne_zero.mpr (cos_padeSqrtAngle_pos hp).ne')

private lemma padeSqrtTangentRoot_add_one {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    padeSqrtTangentRoot N p + 1 =
      Complex.exp ((padeSqrtAngle N p : ℂ) * Complex.I) /
        (Real.cos (padeSqrtAngle N p) : ℂ) := by
  dsimp [padeSqrtTangentRoot]
  have hcos : (Real.cos (padeSqrtAngle N p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (cos_padeSqrtAngle_pos hp).ne'
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  field_simp [hcos]
  ring

private lemma padeSqrtTangentRoot_sub_one {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    padeSqrtTangentRoot N p - 1 =
      -Complex.exp (-((padeSqrtAngle N p : ℂ) * Complex.I)) /
        (Real.cos (padeSqrtAngle N p) : ℂ) := by
  dsimp [padeSqrtTangentRoot]
  have hcos : (Real.cos (padeSqrtAngle N p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (cos_padeSqrtAngle_pos hp).ne'
  have hneg :
      -((padeSqrtAngle N p : ℂ) * Complex.I) = ((-padeSqrtAngle N p : ℝ) : ℂ) * Complex.I := by
    simp
  rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg]
  field_simp [hcos]
  ring

private lemma exp_two_mul_add_one_padeSqrtAngle (N p : ℕ) :
    Complex.exp (((2 * N + 1 : ℕ) : ℂ) * ((padeSqrtAngle N p : ℂ) * Complex.I)) = (-1 : ℂ) ^ p := by
  have hangle : ((2 * N + 1 : ℕ) : ℝ) * padeSqrtAngle N p = (p : ℝ) * Real.pi := by
    rw [padeSqrtAngle_def]
    have hden : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hden]
  have hexp_arg :
      ((2 * N + 1 : ℕ) : ℂ) * ((padeSqrtAngle N p : ℂ) * Complex.I) =
        (p : ℕ) * (Real.pi * Complex.I) := by
    have hc : (((2 * N + 1 : ℕ) : ℝ) : ℂ) * (padeSqrtAngle N p : ℂ) = (p : ℂ) * (Real.pi : ℂ) := by
      exact_mod_cast hangle
    push_cast at hc ⊢
    linear_combination hc * Complex.I
  rw [hexp_arg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma exp_neg_two_mul_add_one_padeSqrtAngle (N p : ℕ) :
    Complex.exp (((2 * N + 1 : ℕ) : ℂ) * (-((padeSqrtAngle N p : ℂ) * Complex.I))) =
      (-1 : ℂ) ^ p := by
  have hneg :
      ((2 * N + 1 : ℕ) : ℂ) * (-((padeSqrtAngle N p : ℂ) * Complex.I)) =
        -(((2 * N + 1 : ℕ) : ℂ) * ((padeSqrtAngle N p : ℂ) * Complex.I)) := by ring
  rw [hneg, Complex.exp_neg, exp_two_mul_add_one_padeSqrtAngle, inv_eq_iff_eq_inv]
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · simp [pow_mul]
  · simp [pow_succ, pow_mul]

private lemma padeSqrtTangentRoot_add_one_pow_odd {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    (padeSqrtTangentRoot N p + 1) ^ (2 * N + 1) =
      (-1 : ℂ) ^ p / (Real.cos (padeSqrtAngle N p) : ℂ) ^ (2 * N + 1) := by
  rw [padeSqrtTangentRoot_add_one hp, div_pow, ← Complex.exp_nat_mul,
    exp_two_mul_add_one_padeSqrtAngle]

private lemma padeSqrtTangentRoot_sub_one_pow_odd {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    (padeSqrtTangentRoot N p - 1) ^ (2 * N + 1) =
      -((-1 : ℂ) ^ p / (Real.cos (padeSqrtAngle N p) : ℂ) ^ (2 * N + 1)) := by
  rw [padeSqrtTangentRoot_sub_one hp, div_pow, neg_pow,
    show (-1 : ℂ) ^ (2 * N + 1) = -1 by rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul],
    ← Complex.exp_nat_mul, exp_neg_two_mul_add_one_padeSqrtAngle]
  ring

private lemma eval_padeSqrtDenomPoly_neg_inv_node {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    (padeSqrtDenomPoly N).eval (-1 / (padeSqrtNode N p : ℂ)) = 0 := by
  have hmul := mul_eval_padeSqrtDenomPoly_sq_sub_one N (padeSqrtTangentRoot N p)
  rw [padeSqrtTangentRoot_sq_sub_one hp, padeSqrtTangentRoot_add_one_pow_odd hp,
    padeSqrtTangentRoot_sub_one_pow_odd hp, add_neg_cancel] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero two_ne_zero (padeSqrtTangentRoot_ne_zero hp))

private lemma eval_padeSqrtNumPoly_neg_inv_node {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    (padeSqrtNumPoly N).eval (-1 / (padeSqrtNode N p : ℂ)) =
      (-1 : ℂ) ^ p / (Real.cos (padeSqrtAngle N p) : ℂ) ^ (2 * N + 1) := by
  have h := eval_padeSqrtNumPoly_sq_sub_one N (padeSqrtTangentRoot N p)
  rw [padeSqrtTangentRoot_sq_sub_one hp, padeSqrtTangentRoot_add_one_pow_odd hp,
    padeSqrtTangentRoot_sub_one_pow_odd hp] at h
  linear_combination h / 2

private lemma natDegree_prod_linear_le {S : Finset ℕ} (N : ℕ) :
    (∏ p ∈ S, (1 + Polynomial.C (padeSqrtNode N p : ℂ) * Polynomial.X)).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp_notMem ih =>
    rw [Finset.prod_insert hp_notMem, Finset.card_insert_of_notMem hp_notMem]
    have hlin : (1 + Polynomial.C (padeSqrtNode N p : ℂ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    exact Polynomial.natDegree_mul_le.trans (by omega)

/-- Nodal factorization $Q_N(X) = 2^{2N} \prod_{p=1}^N (1 + b_{N,p} X)$ of
`Approximation.padeSqrtDenomPoly`. -/
theorem padeSqrtDenomPoly_eq_prod (N : ℕ) :
    padeSqrtDenomPoly N =
      2 ^ (2 * N) *
        ∏ p ∈ Finset.Icc 1 N, (1 + Polynomial.C (padeSqrtNode N p : ℂ) * Polynomial.X) := by
  apply eq_of_natDegree_le_of_eval_zero_and_neg_inv_node (natDegree_padeSqrtDenomPoly N).le
  · have h2deg : (2 ^ (2 * N) : Polynomial ℂ).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (Polynomial.natDegree_pow_le.trans (by simp))
    have hprod_deg :
        (∏ p ∈ Finset.Icc 1 N, (1 + Polynomial.C (padeSqrtNode N p : ℂ) * Polynomial.X)).natDegree ≤
          N :=
      (natDegree_prod_linear_le N).trans (by simp)
    exact Polynomial.natDegree_mul_le.trans (by omega)
  · rw [eval_zero_padeSqrtDenomPoly]
    simp [Polynomial.eval_prod]
  · intro p hp
    rw [eval_padeSqrtDenomPoly_neg_inv_node hp]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
      Polynomial.eval_prod]
    symm
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hp ?_)
    have hb : (padeSqrtNode N p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (padeSqrtNode_pos hp).ne'
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    field_simp [hb]
    ring

private lemma mul_eval_derivative_padeSqrtDenomPoly_sq_sub_one (N : ℕ) (w : ℂ) :
    2 * (padeSqrtDenomPoly N).eval (w ^ 2 - 1) +
        4 * w ^ 2 * (padeSqrtDenomPoly N).derivative.eval (w ^ 2 - 1) =
      (2 * (N : ℂ) + 1) * ((w + 1) ^ (2 * N) + (w - 1) ^ (2 * N)) := by
  have hpoly :
      2 * Polynomial.X * (padeSqrtDenomPoly N).comp (Polynomial.X ^ 2 - 1) =
        (Polynomial.X + 1) ^ (2 * N + 1) + (Polynomial.X - 1) ^ (2 * N + 1) :=
    Polynomial.funext fun z ↦ by
      simpa [Polynomial.eval_comp] using mul_eval_padeSqrtDenomPoly_sq_sub_one N z
  have hderiv := congrArg (fun P : Polynomial ℂ ↦ P.derivative.eval w) hpoly
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
    Polynomial.derivative_one, add_zero, sub_zero, Polynomial.derivative_comp,
    Polynomial.derivative_pow, Nat.add_sub_cancel, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] at hderiv
  linear_combination hderiv

private lemma padeSqrtTangentRoot_pow_even_sum {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    (padeSqrtTangentRoot N p + 1) ^ (2 * N) + (padeSqrtTangentRoot N p - 1) ^ (2 * N) =
      2 * (-1 : ℂ) ^ p * (Real.cos (padeSqrtAngle N p) : ℂ) /
        (Real.cos (padeSqrtAngle N p) : ℂ) ^ (2 * N) := by
  rw [padeSqrtTangentRoot_add_one hp, padeSqrtTangentRoot_sub_one hp, div_pow, div_pow, neg_pow,
    show (-1 : ℂ) ^ (2 * N) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp_sum :
      Complex.exp (((2 * N : ℕ) : ℂ) * ((padeSqrtAngle N p : ℂ) * Complex.I)) +
          Complex.exp (((2 * N : ℕ) : ℂ) * (-((padeSqrtAngle N p : ℂ) * Complex.I))) =
        2 * (-1 : ℂ) ^ p * (Real.cos (padeSqrtAngle N p) : ℂ) := by
    have htheta : (2 * N : ℕ) * padeSqrtAngle N p = (p : ℝ) * Real.pi - padeSqrtAngle N p := by
      have hfull : ((2 * N + 1 : ℕ) : ℝ) * padeSqrtAngle N p = (p : ℝ) * Real.pi := by
        rw [padeSqrtAngle_def]
        have hden : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hden]
      push_cast at hfull ⊢
      linarith
    have hp1 :
        ((2 * N : ℕ) : ℂ) * ((padeSqrtAngle N p : ℂ) * Complex.I) =
          (((2 * N : ℕ) * padeSqrtAngle N p : ℝ) : ℂ) * Complex.I := by simp [mul_assoc]
    have hp2 :
        ((2 * N : ℕ) : ℂ) * (-((padeSqrtAngle N p : ℂ) * Complex.I)) =
          ((-(2 * N : ℕ) * padeSqrtAngle N p : ℝ) : ℂ) * Complex.I := by simp [mul_assoc]
    rw [hp1, hp2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -(2 * N : ℕ) * padeSqrtAngle N p = -((2 * N : ℕ) * padeSqrtAngle N p) by ring,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    have hcos_id : Real.cos ((2 * N : ℕ) * padeSqrtAngle N p) =
        (-1 : ℝ) ^ p * Real.cos (padeSqrtAngle N p) := by
      rw [htheta, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      ring
    have hcos_c : (Real.cos ((2 * N : ℕ) * padeSqrtAngle N p) : ℂ) =
        (-1 : ℂ) ^ p * (Real.cos (padeSqrtAngle N p) : ℂ) := by exact_mod_cast hcos_id
    rw [hcos_c]
    ring
  rw [← add_div, hexp_sum]

private lemma eval_padeSqrtNumPoly_neg_inv_node_eq_deriv {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    (padeSqrtNumPoly N).eval (-1 / (padeSqrtNode N p : ℂ)) =
      -((padeSqrtWeight N p : ℂ) / (padeSqrtNode N p : ℂ) ^ 2) *
        (padeSqrtDenomPoly N).derivative.eval (-1 / (padeSqrtNode N p : ℂ)) := by
  have hd := mul_eval_derivative_padeSqrtDenomPoly_sq_sub_one N (padeSqrtTangentRoot N p)
  rw [padeSqrtTangentRoot_sq_sub_one hp, eval_padeSqrtDenomPoly_neg_inv_node hp, mul_zero, zero_add,
    padeSqrtTangentRoot_pow_even_sum hp] at hd
  have hw2 : padeSqrtTangentRoot N p ^ 2 =
      -(Real.sin (padeSqrtAngle N p) : ℂ) ^ 2 / (Real.cos (padeSqrtAngle N p) : ℂ) ^ 2 := by
    dsimp [padeSqrtTangentRoot]
    rw [div_pow, mul_pow, Complex.I_sq, neg_one_mul]
  rw [hw2] at hd
  rw [eval_padeSqrtNumPoly_neg_inv_node hp]
  set s : ℂ := (Real.sin (padeSqrtAngle N p) : ℂ)
  set c : ℂ := (Real.cos (padeSqrtAngle N p) : ℂ)
  set dval : ℂ := (padeSqrtDenomPoly N).derivative.eval (-1 / (padeSqrtNode N p : ℂ))
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (cos_padeSqrtAngle_pos hp).ne'
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (sin_padeSqrtAngle_pos hp).ne'
  have hden : (2 * (N : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show (2 * (N : ℝ) + 1) ≠ 0 by positivity)
  have hweight : (padeSqrtWeight N p : ℂ) = 2 / (2 * (N : ℂ) + 1) * s ^ 2 := by
    rw [padeSqrtWeight_def]
    simp [s]
  have hnode : (padeSqrtNode N p : ℂ) = c ^ 2 := by
    rw [padeSqrtNode_def]
    simp [c]
  rw [hweight, hnode]
  have h4s : (4 : ℂ) * s ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)
  apply mul_left_cancel₀ h4s
  have hd' : 4 * s ^ 2 * dval = -(2 * (N : ℂ) + 1) * 2 * (-1 : ℂ) ^ p * c ^ 3 / c ^ (2 * N) := by
    field_simp [hc] at hd ⊢
    linear_combination -hd
  calc
    4 * s ^ 2 * ((-1 : ℂ) ^ p / c ^ (2 * N + 1))
      = -(2 / (2 * (N : ℂ) + 1) * s ^ 2 / (c ^ 2) ^ 2) *
          (-(2 * (N : ℂ) + 1) * 2 * (-1 : ℂ) ^ p * c ^ 3 / c ^ (2 * N)) := by
          rw [pow_succ c (2 * N)]
          field_simp [hc, hden]
          ring
    _ = -(2 / (2 * (N : ℂ) + 1) * s ^ 2 / (c ^ 2) ^ 2) * (4 * s ^ 2 * dval) := by rw [hd']
    _ = 4 * s ^ 2 * (-(2 / (2 * (N : ℂ) + 1) * s ^ 2 / (c ^ 2) ^ 2) * dval) := by ring

private noncomputable def padeSqrtEraseProd (N p : ℕ) : Polynomial ℂ :=
  2 ^ (2 * N) *
    ∏ q ∈ (Finset.Icc 1 N).erase p, (1 + Polynomial.C (padeSqrtNode N q : ℂ) * Polynomial.X)

private lemma padeSqrtDenomPoly_eq_mul_eraseProd {N p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    padeSqrtDenomPoly N =
      (1 + Polynomial.C (padeSqrtNode N p : ℂ) * Polynomial.X) * padeSqrtEraseProd N p := by
  rw [padeSqrtDenomPoly_eq_prod, padeSqrtEraseProd, ← Finset.mul_prod_erase _ _ hp]
  ring

private lemma padeSqrtNumPoly_eq_cleared_sum (N : ℕ) :
    padeSqrtNumPoly N =
      padeSqrtDenomPoly N +
        ∑ p ∈ Finset.Icc 1 N,
          Polynomial.C (padeSqrtWeight N p : ℂ) * Polynomial.X * padeSqrtEraseProd N p := by
  apply eq_of_natDegree_le_of_eval_zero_and_neg_inv_node (natDegree_padeSqrtNumPoly N).le
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (natDegree_padeSqrtDenomPoly N).le ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp ↦ ?_
    have hcard_erase : ((Finset.Icc 1 N).erase p).card + 1 = N := by
      rw [Finset.card_erase_add_one hp, Nat.card_Icc, show N + 1 - 1 = N by omega]
    have herase_deg : (padeSqrtEraseProd N p).natDegree ≤ ((Finset.Icc 1 N).erase p).card := by
      dsimp [padeSqrtEraseProd]
      have h2deg : (2 ^ (2 * N) : Polynomial ℂ).natDegree = 0 :=
        Nat.eq_zero_of_le_zero (Polynomial.natDegree_pow_le.trans (by simp))
      have hprod_deg := natDegree_prod_linear_le (S := (Finset.Icc 1 N).erase p) N
      exact Polynomial.natDegree_mul_le.trans (by omega)
    have hCX : (Polynomial.C (padeSqrtWeight N p : ℂ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    exact Polynomial.natDegree_mul_le.trans (by omega)
  · rw [eval_zero_padeSqrtNumPoly, Polynomial.eval_add, eval_zero_padeSqrtDenomPoly,
      Polynomial.eval_finsetSum]
    simp
  · intro p hp
    let zp : ℂ := -1 / (padeSqrtNode N p : ℂ)
    have hbp : (padeSqrtNode N p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (padeSqrtNode_pos hp).ne'
    have hlin_zero : (1 + Polynomial.C (padeSqrtNode N p : ℂ) * Polynomial.X).eval zp = 0 := by
      dsimp [zp]
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      field_simp [hbp]
      ring
    have hderiv_at_zp :
        (padeSqrtDenomPoly N).derivative.eval zp =
          (padeSqrtNode N p : ℂ) * (padeSqrtEraseProd N p).eval zp := by
      have hfac := congrArg (fun P : Polynomial ℂ ↦ P.derivative.eval zp)
        (padeSqrtDenomPoly_eq_mul_eraseProd hp)
      have hlin_deriv :
          Polynomial.derivative (1 + Polynomial.C (padeSqrtNode N p : ℂ) * Polynomial.X) =
            Polynomial.C (padeSqrtNode N p : ℂ) := by simp
      rw [Polynomial.derivative_mul, hlin_deriv, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_mul, hlin_zero, zero_mul, add_zero] at hfac
      exact hfac
    rw [Polynomial.eval_add, eval_padeSqrtDenomPoly_neg_inv_node hp, zero_add,
      Polynomial.eval_finsetSum, Finset.sum_eq_single p]
    · rw [eval_padeSqrtNumPoly_neg_inv_node_eq_deriv hp, hderiv_at_zp]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp [zp]
      field_simp [hbp]
    · intro r hr hrp
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, padeSqrtEraseProd,
        Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_prod]
      have hp_erase : p ∈ (Finset.Icc 1 N).erase r := Finset.mem_erase.mpr ⟨hrp.symm, hp⟩
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.prod_eq_zero hp_erase hlin_zero))
    · intro hp_abs
      exact absurd hp hp_abs

/-- Partial-fraction identity $R_N(z) = P_N(z) / Q_N(z)$ at every $z \in \mathbb{C}$ avoiding the
$N$ poles $-1 / b_{N,p}$ ($1 \le p \le N$). -/
theorem padeSqrt_eq_eval_div_eval {N : ℕ} {z : ℂ}
    (hz : ∀ p ∈ Finset.Icc 1 N, 1 + (padeSqrtNode N p : ℂ) * z ≠ 0) :
    padeSqrt N z = (padeSqrtNumPoly N).eval z / (padeSqrtDenomPoly N).eval z := by
  have hQ_ne : (padeSqrtDenomPoly N).eval z ≠ 0 := by
    rw [padeSqrtDenomPoly_eq_prod]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (Finset.prod_ne_zero_iff.mpr hz)
  rw [padeSqrtNumPoly_eq_cleared_sum, Polynomial.eval_add, add_div, div_self hQ_ne, padeSqrt_def]
  congr 1
  rw [Polynomial.eval_finsetSum, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hfac : (padeSqrtDenomPoly N).eval z =
      (1 + (padeSqrtNode N p : ℂ) * z) * (padeSqrtEraseProd N p).eval z := by
    simpa using congrArg (Polynomial.eval z) (padeSqrtDenomPoly_eq_mul_eraseProd hp)
  have hp_ne : 1 + (padeSqrtNode N p : ℂ) * z ≠ 0 := hz p hp
  have herase_ne : (padeSqrtEraseProd N p).eval z ≠ 0 := fun h0 ↦
    hQ_ne (by rw [hfac, h0, mul_zero])
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [hfac]
  field_simp [hp_ne, herase_ne]

/-- Exact value $R_{N,\mathbb{R}}(-1) = \frac{1}{2N + 1}$ of the real Padé approximant at the
branch point $x = -1$. -/
theorem realPadeSqrt_neg_one (N : ℕ) : realPadeSqrt N (-1) = 1 / (2 * (N : ℝ) + 1) := by
  rw [realPadeSqrt_def]
  have hterm : ∀ p ∈ Finset.Icc 1 N,
      padeSqrtWeight N p * (-1 : ℝ) / (1 + padeSqrtNode N p * (-1 : ℝ)) =
        -(2 / (2 * (N : ℝ) + 1)) := by
    intro p hp
    rw [padeSqrtWeight_def, padeSqrtNode_def]
    have h1 : 1 + Real.cos (padeSqrtAngle N p) ^ 2 * (-1 : ℝ) =
        Real.sin (padeSqrtAngle N p) ^ 2 := by
      linear_combination -Real.sin_sq_add_cos_sq (padeSqrtAngle N p)
    have hsin : Real.sin (padeSqrtAngle N p) ≠ 0 := (sin_padeSqrtAngle_pos hp).ne'
    rw [h1]
    field_simp [hsin]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
    show N + 1 - 1 = N by omega, nsmul_eq_mul]
  have hden : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Exact value $R_N(-1) = \frac{1}{2N + 1}$ of the complex Padé approximant at the branch point
$z = -1$. -/
theorem padeSqrt_neg_one (N : ℕ) : padeSqrt N (-1) = 1 / (2 * (N : ℂ) + 1) := by
  have h := padeSqrt_ofReal N (-1)
  rw [realPadeSqrt_neg_one] at h
  simpa using h

end AlgebraicIdentities

/-! ### 4. Cayley Ratio Formula, Cut-Plane Convergence, and Branch-Cut Sharpness -/

section Convergence

/-- Pointwise convergence $\lim_{N \to \infty} R_N(-1) = 0$ at the branch point $z = -1$. -/
theorem tendsto_padeSqrt_neg_one :
    Filter.Tendsto (fun N : ℕ ↦ padeSqrt N (-1)) Filter.atTop (nhds 0) := by
  have hatTop : Filter.Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun N : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop
  have hreal : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (2 * (N : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hatTop
  have hc := (Complex.continuous_ofReal.tendsto 0).comp hreal
  simp only [Complex.ofReal_zero] at hc
  refine hc.congr fun N ↦ ?_
  rw [Function.comp_apply, padeSqrt_neg_one]
  push_cast
  rfl

private lemma norm_cayley_lt_one_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    ‖(w - 1) / (w + 1)‖ < 1 := by
  have hw1_pos : 0 < ‖w + 1‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  rw [norm_div, div_lt_one hw1_pos, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.add_re, Complex.add_im, add_zero]
  nlinarith

private lemma sq_mem_slitPlane_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    w ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, sq]
  by_cases him : w.im = 0
  · left
    simp only [Complex.mul_re, him, mul_zero, sub_zero]
    exact mul_pos hw hw
  · right
    simp only [Complex.mul_im]
    rw [show w.re * w.im + w.im * w.re = 2 * w.re * w.im by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') him

/-- Cayley ratio formula for $R_N(w^2 - 1)$ whenever $w \in \mathbb{C}$ lies in the open right
half-plane $\mathrm{Re}\,w > 0$. -/
theorem padeSqrt_sq_sub_one_of_re_pos {w : ℂ} (hw : 0 < w.re) (N : ℕ) :
    padeSqrt N (w ^ 2 - 1) =
      w * (1 - ((w - 1) / (w + 1)) ^ (2 * N + 1)) /
        (1 + ((w - 1) / (w + 1)) ^ (2 * N + 1)) := by
  have hslit : 1 + (w ^ 2 - 1) ∈ Complex.slitPlane := by
    simpa using sq_mem_slitPlane_of_re_pos hw
  have hpole : ∀ p ∈ Finset.Icc 1 N, 1 + (padeSqrtNode N p : ℂ) * (w ^ 2 - 1) ≠ 0 :=
    fun p hp ↦ one_add_padeSqrtNode_mul_ne_zero_of_mem_slitPlane hp hslit
  rw [padeSqrt_eq_eval_div_eval hpole]
  have hw1 : w + 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hq_lt : ‖((w - 1) / (w + 1)) ^ (2 * N + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (norm_cayley_lt_one_of_re_pos hw) (by omega)
  have h1q_ne : 1 + ((w - 1) / (w + 1)) ^ (2 * N + 1) ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hq_lt
    exact lt_irrefl 1 hq_lt
  have hw1_pow : (w + 1) ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ hw1
  have hnum_id :
      (w + 1) ^ (2 * N + 1) * (1 - ((w - 1) / (w + 1)) ^ (2 * N + 1)) =
        2 * (padeSqrtNumPoly N).eval (w ^ 2 - 1) := by
    rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ hw1_pow, eval_padeSqrtNumPoly_sq_sub_one]
  have hden_id :
      (w + 1) ^ (2 * N + 1) * (1 + ((w - 1) / (w + 1)) ^ (2 * N + 1)) =
        2 * w * (padeSqrtDenomPoly N).eval (w ^ 2 - 1) := by
    rw [div_pow, mul_add, mul_one, mul_div_cancel₀ _ hw1_pow, mul_eval_padeSqrtDenomPoly_sq_sub_one]
  have hQ_ne : (padeSqrtDenomPoly N).eval (w ^ 2 - 1) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hden_id
    exact mul_ne_zero hw1_pow h1q_ne hden_id
  rw [div_eq_div_iff hQ_ne h1q_ne]
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℂ)) hw1_pow)
  calc
    2 * (w + 1) ^ (2 * N + 1) *
        ((padeSqrtNumPoly N).eval (w ^ 2 - 1) * (1 + ((w - 1) / (w + 1)) ^ (2 * N + 1)))
      = 2 * (padeSqrtNumPoly N).eval (w ^ 2 - 1) *
          ((w + 1) ^ (2 * N + 1) * (1 + ((w - 1) / (w + 1)) ^ (2 * N + 1))) := by ring
    _ = (w + 1) ^ (2 * N + 1) * (1 - ((w - 1) / (w + 1)) ^ (2 * N + 1)) *
          (2 * w * (padeSqrtDenomPoly N).eval (w ^ 2 - 1)) := by rw [← hnum_id, hden_id]
    _ = 2 * (w + 1) ^ (2 * N + 1) *
          (w * (1 - ((w - 1) / (w + 1)) ^ (2 * N + 1)) *
            (padeSqrtDenomPoly N).eval (w ^ 2 - 1)) := by ring

/-- Pointwise convergence $\lim_{N \to \infty} R_N(z) = (1 + z)^{1/2}$ whenever
$1 + z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem tendsto_padeSqrt_of_mem_slitPlane {z : ℂ} (hz : 1 + z ∈ Complex.slitPlane) :
    Filter.Tendsto (fun N : ℕ ↦ padeSqrt N z) Filter.atTop
      (nhds ((1 + z) ^ ((1 : ℂ) / 2))) := by
  set u : ℂ := 1 + z
  set w : ℂ := u ^ ((1 : ℂ) / 2)
  have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hz
  have harg_lt_pi : u.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi u) (Complex.slitPlane_arg_ne_pi hz)
  have harg_gt_neg_pi : -Real.pi < u.arg := Complex.neg_pi_lt_arg u
  have hw_sq : w ^ 2 - 1 = z := by
    have hsq : w ^ 2 = u := by
      dsimp [w]
      rw [Complex.cpow_def_of_ne_zero hu0, ← Complex.exp_nat_mul,
        show ((2 : ℕ) : ℂ) * (Complex.log u * (1 / 2)) = Complex.log u by push_cast; ring,
        Complex.exp_log hu0]
    rw [hsq]
    dsimp [u]
    ring
  have hw_re : 0 < w.re := by
    dsimp [w]
    rw [Complex.cpow_def_of_ne_zero hu0, Complex.exp_re]
    have him : (Complex.log u * (1 / 2)).im = u.arg / 2 := by
      have h12 : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [h12, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.log_im]
      ring
    rw [him]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hq_norm : ‖(w - 1) / (w + 1)‖ < 1 := norm_cayley_lt_one_of_re_pos hw_re
  have hodd_atTop : Filter.Tendsto (fun N : ℕ ↦ 2 * N + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun N : ℕ ↦ show N ≤ 2 * N + 1 by omega) Filter.tendsto_id
  have hq_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ ((w - 1) / (w + 1)) ^ (2 * N + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm).comp hodd_atTop
  have hnum_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ w * (1 - ((w - 1) / (w + 1)) ^ (2 * N + 1)))
        Filter.atTop (nhds (w * (1 - 0))) :=
    (tendsto_const_nhds.sub hq_tendsto).const_mul w
  have hden_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ 1 + ((w - 1) / (w + 1)) ^ (2 * N + 1))
        Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hq_tendsto
  have hdiv := Filter.Tendsto.div hnum_tendsto hden_tendsto (by norm_num)
  simp only [sub_zero, mul_one, add_zero, div_one] at hdiv
  refine hdiv.congr fun N ↦ ?_
  dsimp only [Pi.div_apply]
  rw [← hw_sq, padeSqrt_sq_sub_one_of_re_pos hw_re N]

/-- Pointwise convergence $\lim_{N \to \infty} R_N(z) = (1 + z)^{1/2}$ on the entire cut plane plus
branch point $\{z \in \mathbb{C} : 1 + z \notin (-\infty, 0]\} \cup \{-1\}$. -/
theorem tendsto_padeSqrt_of_mem_slitPlane_or_eq_neg_one {z : ℂ}
    (hz : 1 + z ∈ Complex.slitPlane ∨ z = -1) :
    Filter.Tendsto (fun N : ℕ ↦ padeSqrt N z) Filter.atTop
      (nhds ((1 + z) ^ ((1 : ℂ) / 2))) := by
  rcases hz with hslit | rfl
  · exact tendsto_padeSqrt_of_mem_slitPlane hslit
  · rw [add_neg_cancel, Complex.zero_cpow (by norm_num)]
    exact tendsto_padeSqrt_neg_one

/-- Vanishing imaginary part $\mathrm{Im}\,R_N(-2) = 0$ on the branch cut at $z = -2$. -/
theorem im_padeSqrt_neg_two (N : ℕ) : (padeSqrt N (-2)).im = 0 := by
  rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, padeSqrt_ofReal, Complex.ofReal_im]

/-- Non-convergence of $R_N(-2)$ to the principal square root $(1 + (-2))^{1/2} = i$ on the
negative real branch cut. -/
theorem not_tendsto_padeSqrt_neg_two :
    ¬ Filter.Tendsto (fun N : ℕ ↦ padeSqrt N (-2)) Filter.atTop
        (nhds ((1 + (-2 : ℂ)) ^ ((1 : ℂ) / 2))) := by
  intro htend
  have hval : (1 + (-2 : ℂ)) ^ ((1 : ℂ) / 2) = Complex.I := by
    rw [show (1 : ℂ) + (-2 : ℂ) = -1 by norm_num, Complex.cpow_def_of_ne_zero (by norm_num),
      Complex.log_neg_one,
      show (Real.pi : ℂ) * Complex.I * (1 / 2) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  rw [hval] at htend
  have him_tend :
      Filter.Tendsto (fun N : ℕ ↦ (padeSqrt N (-2)).im) Filter.atTop (nhds Complex.I.im) :=
    (Complex.continuous_im.tendsto Complex.I).comp htend
  have him_zero :
      Filter.Tendsto (fun N : ℕ ↦ (padeSqrt N (-2)).im) Filter.atTop (nhds 0) := by
    simp [im_padeSqrt_neg_two]
  have h01 : (0 : ℝ) = Complex.I.im := tendsto_nhds_unique him_zero him_tend
  simp at h01

end Convergence

/-! ### 5. Milinazzo–Zala–Brooke Rotated-Branch-Cut Padé Approximation -/

section RotatedBranchCut

/-- Constant term $C_0(N, \xi) = e^{i\xi/2} R_N(e^{-i\xi} - 1)$ of the rotated-branch-cut Padé
square-root approximant. -/
noncomputable def rotatedPadeSqrtC0 (N : ℕ) (ξ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ξ : ℂ) / 2) * padeSqrt N (Complex.exp (-Complex.I * (ξ : ℂ)) - 1)

theorem rotatedPadeSqrtC0_def (N : ℕ) (ξ : ℝ) :
    rotatedPadeSqrtC0 N ξ =
      Complex.exp (Complex.I * (ξ : ℂ) / 2) *
        padeSqrt N (Complex.exp (-Complex.I * (ξ : ℂ)) - 1) := rfl

@[simp, grind =]
theorem rotatedPadeSqrtC0_zero_left (ξ : ℝ) :
    rotatedPadeSqrtC0 0 ξ = Complex.exp (Complex.I * (ξ : ℂ) / 2) := by simp [rotatedPadeSqrtC0]

/-- Numerator weight $A_p(N, \xi) = \frac{e^{-i\xi/2} a_{N,p}}{(1 + b_{N,p}(e^{-i\xi} - 1))^2}$ of
the rotated-branch-cut Padé square-root approximant. -/
noncomputable def rotatedPadeSqrtA (N p : ℕ) (ξ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (ξ : ℂ) / 2) * (padeSqrtWeight N p : ℂ) /
    (1 + (padeSqrtNode N p : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ)) - 1)) ^ 2

theorem rotatedPadeSqrtA_def (N p : ℕ) (ξ : ℝ) :
    rotatedPadeSqrtA N p ξ =
      Complex.exp (-Complex.I * (ξ : ℂ) / 2) * (padeSqrtWeight N p : ℂ) /
        (1 + (padeSqrtNode N p : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ)) - 1)) ^ 2 := rfl

/-- Denominator coefficient $B_p(N, \xi) = \frac{e^{-i\xi} b_{N,p}}{1 + b_{N,p}(e^{-i\xi} - 1)}$ of
the rotated-branch-cut Padé square-root approximant. -/
noncomputable def rotatedPadeSqrtB (N p : ℕ) (ξ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (ξ : ℂ)) * (padeSqrtNode N p : ℂ) /
    (1 + (padeSqrtNode N p : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ)) - 1))

theorem rotatedPadeSqrtB_def (N p : ℕ) (ξ : ℝ) :
    rotatedPadeSqrtB N p ξ =
      Complex.exp (-Complex.I * (ξ : ℂ)) * (padeSqrtNode N p : ℂ) /
        (1 + (padeSqrtNode N p : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ)) - 1)) := rfl

/-- Milinazzo–Zala–Brooke rotated-branch-cut $[N/N]$ Padé rational approximant
$R_{N,\xi}(\zeta) = C_0(N,\xi) + \sum_{p=1}^N \frac{A_p(N,\xi) \zeta}{1 + B_p(N,\xi) \zeta}$. -/
noncomputable def rotatedPadeSqrt (N : ℕ) (ξ : ℝ) (ζ : ℂ) : ℂ :=
  rotatedPadeSqrtC0 N ξ +
    ∑ p ∈ Finset.Icc 1 N, rotatedPadeSqrtA N p ξ * ζ / (1 + rotatedPadeSqrtB N p ξ * ζ)

theorem rotatedPadeSqrt_def (N : ℕ) (ξ : ℝ) (ζ : ℂ) :
    rotatedPadeSqrt N ξ ζ =
      rotatedPadeSqrtC0 N ξ +
        ∑ p ∈ Finset.Icc 1 N, rotatedPadeSqrtA N p ξ * ζ / (1 + rotatedPadeSqrtB N p ξ * ζ) := rfl

@[simp, grind =]
theorem rotatedPadeSqrt_zero_left (ξ : ℝ) (ζ : ℂ) :
    rotatedPadeSqrt 0 ξ ζ = Complex.exp (Complex.I * (ξ : ℂ) / 2) := by simp [rotatedPadeSqrt]

@[simp, grind =]
theorem rotatedPadeSqrt_zero_right (N : ℕ) (ξ : ℝ) :
    rotatedPadeSqrt N ξ 0 = rotatedPadeSqrtC0 N ξ := by simp [rotatedPadeSqrt]

private lemma im_exp_neg_I_mul_ofReal (ξ : ℝ) :
    (Complex.exp (-Complex.I * (ξ : ℂ))).im = -Real.sin ξ := by
  have h : -Complex.I * (ξ : ℂ) = (-(ξ : ℂ)) * Complex.I := by ring
  rw [h, Complex.exp_mul_I]
  simp [← Complex.ofReal_sin]

/-- Nonvanishing of $1 + b_{N,p}(e^{-i\xi} - 1)$ whenever $\sin\xi \ne 0$ and $1 \le p \le N$. -/
theorem one_add_padeSqrtNode_mul_exp_sub_one_ne_zero {N p : ℕ} {ξ : ℝ} (hξ : Real.sin ξ ≠ 0)
    (hp : p ∈ Finset.Icc 1 N) :
    1 + (padeSqrtNode N p : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ)) - 1) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.sub_im, im_exp_neg_I_mul_ofReal, sub_zero, Complex.ofReal_im, zero_mul, add_zero,
    Complex.zero_im] at him
  exact mul_ne_zero (padeSqrtNode_pos hp).ne' (neg_ne_zero.mpr hξ) him

/-- Pole-freeness $1 + B_p(N,\xi) u \ne 0$ along the entire real line $u \in \mathbb{R}$ whenever
$\sin\xi \ne 0$ and $1 \le p \le N$. -/
theorem one_add_rotatedPadeSqrtB_mul_ofReal_ne_zero {N p : ℕ} {ξ : ℝ} (hξ : Real.sin ξ ≠ 0)
    (hp : p ∈ Finset.Icc 1 N) (u : ℝ) :
    1 + rotatedPadeSqrtB N p ξ * (u : ℂ) ≠ 0 := by
  have hD0 : 1 + (padeSqrtNode N p : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ)) - 1) ≠ 0 :=
    one_add_padeSqrtNode_mul_exp_sub_one_ne_zero hξ hp
  intro h0
  have hmul :
      (1 + (padeSqrtNode N p : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ)) - 1)) *
        (1 + rotatedPadeSqrtB N p ξ * (u : ℂ)) = 0 := by rw [h0, mul_zero]
  rw [rotatedPadeSqrtB_def] at hmul
  set e : ℂ := Complex.exp (-Complex.I * (ξ : ℂ))
  have hsimp :
      (1 + (padeSqrtNode N p : ℂ) * (e - 1)) *
          (1 + e * (padeSqrtNode N p : ℂ) / (1 + (padeSqrtNode N p : ℂ) * (e - 1)) * (u : ℂ)) =
        ((1 - padeSqrtNode N p : ℝ) : ℂ) + ((padeSqrtNode N p * (1 + u) : ℝ) : ℂ) * e := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_add]
    field_simp [hD0]
    ring
  rw [hsimp] at hmul
  by_cases hu : 1 + u = 0
  · rw [hu, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at hmul
    linarith [padeSqrtNode_lt_one hp, Complex.ofReal_eq_zero.mp hmul]
  · have him := congrArg Complex.im hmul
    simp only [e, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      im_exp_neg_I_mul_ofReal, zero_mul, add_zero, Complex.zero_im] at him
    exact mul_ne_zero (mul_ne_zero (padeSqrtNode_pos hp).ne' hu) (neg_ne_zero.mpr hξ) him

/-- Exact branch-rotation identity
$R_{N,\xi}(\zeta) = e^{i\xi/2} R_N(e^{-i\xi}(1 + \zeta) - 1)$ whenever $\sin\xi \ne 0$ and
$1 + B_p(N,\xi)\zeta \ne 0$ for all $1 \le p \le N$. -/
theorem rotatedPadeSqrt_eq_exp_mul_padeSqrt {N : ℕ} {ξ : ℝ} {ζ : ℂ} (hξ : Real.sin ξ ≠ 0)
    (hζ : ∀ p ∈ Finset.Icc 1 N, 1 + rotatedPadeSqrtB N p ξ * ζ ≠ 0) :
    rotatedPadeSqrt N ξ ζ =
      Complex.exp (Complex.I * (ξ : ℂ) / 2) *
        padeSqrt N (Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + ζ) - 1) := by
  rw [rotatedPadeSqrt_def, rotatedPadeSqrtC0_def, padeSqrt_def, padeSqrt_def,
    mul_add, mul_one, mul_add, mul_one, add_assoc, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hD : 1 + (padeSqrtNode N p : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ)) - 1) ≠ 0 :=
    one_add_padeSqrtNode_mul_exp_sub_one_ne_zero hξ hp
  have hB : 1 + rotatedPadeSqrtB N p ξ * ζ ≠ 0 := hζ p hp
  have hexp :
      Complex.exp (Complex.I * (ξ : ℂ) / 2) * Complex.exp (-Complex.I * (ξ : ℂ)) =
        Complex.exp (-Complex.I * (ξ : ℂ) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [rotatedPadeSqrtA_def]
  set e : ℂ := Complex.exp (-Complex.I * (ξ : ℂ))
  set eh : ℂ := Complex.exp (Complex.I * (ξ : ℂ) / 2)
  set a : ℂ := (padeSqrtWeight N p : ℂ)
  set b : ℂ := (padeSqrtNode N p : ℂ)
  set D : ℂ := 1 + b * (e - 1)
  set B : ℂ := rotatedPadeSqrtB N p ξ
  have hDB : D * B = e * b := by
    dsimp [D, B]
    rw [rotatedPadeSqrtB_def]
    exact mul_div_cancel₀ _ hD
  have hD1_eq : 1 + b * (e * (1 + ζ) - 1) = D * (1 + B * ζ) := by
    calc
      1 + b * (e * (1 + ζ) - 1) = D + e * b * ζ := by dsimp [D]; ring
      _ = D + D * B * ζ := by rw [← hDB]
      _ = D * (1 + B * ζ) := by ring
  have hB' : 1 + ζ * B ≠ 0 := by rw [mul_comm]; exact hB
  rw [hD1_eq, ← hexp]
  field_simp [hD, hB, hB']
  dsimp [D] at hDB ⊢
  linear_combination eh * a * ((e - 1) * ζ) * hDB

private lemma tendsto_rotatedPadeSqrt_ofReal_aux {ξ : ℝ} (hξ : Real.sin ξ ≠ 0) (u : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ rotatedPadeSqrt N ξ (u : ℂ)) Filter.atTop
      (nhds (Complex.exp (Complex.I * (ξ : ℂ) / 2) *
        (Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + (u : ℂ))) ^ ((1 : ℂ) / 2))) := by
  have hz : 1 + (Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + (u : ℂ)) - 1) ∈ Complex.slitPlane ∨
      Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + (u : ℂ)) - 1 = -1 := by
    by_cases hu : 1 + u = 0
    · right
      have hu_c : (1 : ℂ) + (u : ℂ) = 0 := by exact_mod_cast hu
      rw [hu_c, mul_zero, zero_sub]
    · left
      have h1 : 1 + (Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + (u : ℂ)) - 1) =
          ((1 + u : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ)) := by push_cast; ring
      rw [h1, Complex.mem_slitPlane_iff]
      right
      simp only [Complex.mul_im, Complex.ofReal_re, im_exp_neg_I_mul_ofReal, Complex.ofReal_im,
        zero_mul, add_zero]
      exact mul_ne_zero hu (neg_ne_zero.mpr hξ)
  have htend := (tendsto_padeSqrt_of_mem_slitPlane_or_eq_neg_one hz).const_mul
    (Complex.exp (Complex.I * (ξ : ℂ) / 2))
  rw [show 1 + (Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + (u : ℂ)) - 1) =
    Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + (u : ℂ)) by ring] at htend
  refine htend.congr fun N ↦ ?_
  exact (rotatedPadeSqrt_eq_exp_mul_padeSqrt hξ
    (fun p hp ↦ one_add_rotatedPadeSqrtB_mul_ofReal_ne_zero hξ hp u)).symm

private lemma exp_half_log_eq_sqrt {r : ℝ} (hr : 0 < r) :
    Real.exp (Real.log r / 2) = Real.sqrt r := by
  symm
  rw [Real.sqrt_eq_iff_eq_sq hr.le (Real.exp_nonneg _), sq, ← Real.exp_add, add_halves,
    Real.exp_log hr]

private lemma sin_ne_zero_of_mem_Ioo_neg_pi_pi {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hξ0 : ξ ≠ 0) : Real.sin ξ ≠ 0 := by
  rcases lt_or_gt_of_ne hξ0 with hneg | hpos
  · have hpos' : 0 < Real.sin (-ξ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hξ.1])
    rw [Real.sin_neg] at hpos'
    linarith
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos hξ.2).ne'

/-- For every nonzero rotation angle $\xi \in (-\pi, \pi)$ and every $u > -1$,
$\lim_{N \to \infty} R_{N,\xi}(u) = \sqrt{1 + u}$. -/
theorem tendsto_rotatedPadeSqrt_ofReal_of_gt_neg_one {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (-Real.pi) Real.pi) (hξ0 : ξ ≠ 0) {u : ℝ} (hu : -1 < u) :
    Filter.Tendsto (fun N : ℕ ↦ rotatedPadeSqrt N ξ (u : ℂ)) Filter.atTop
      (nhds (Real.sqrt (1 + u) : ℂ)) := by
  have hsin : Real.sin ξ ≠ 0 := sin_ne_zero_of_mem_Ioo_neg_pi_pi hξ hξ0
  have hr : 0 < 1 + u := by linarith
  have hval :
      Complex.exp (Complex.I * (ξ : ℂ) / 2) *
          (Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + (u : ℂ))) ^ ((1 : ℂ) / 2) =
        (Real.sqrt (1 + u) : ℂ) := by
    have hmul : Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + (u : ℂ)) =
        ((1 + u : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ)) := by push_cast; ring
    have hne : ((1 + u : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
    have him1 : -Real.pi < (-Complex.I * (ξ : ℂ)).im := by
      simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, zero_mul, Complex.neg_im,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith [hξ.2]
    have him2 : (-Complex.I * (ξ : ℂ)).im ≤ Real.pi := by
      simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, zero_mul, Complex.neg_im,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith [hξ.1]
    rw [hmul, Complex.cpow_def_of_ne_zero hne,
      Complex.log_ofReal_mul hr (Complex.exp_ne_zero _), Complex.log_exp him1 him2,
      ← Complex.exp_add]
    have hexp_arg :
        Complex.I * (ξ : ℂ) / 2 + ((Real.log (1 + u) : ℂ) + -Complex.I * (ξ : ℂ)) * (1 / 2) =
          ((Real.log (1 + u) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp_arg, ← Complex.ofReal_exp, exp_half_log_eq_sqrt hr]
  rw [← hval]
  exact tendsto_rotatedPadeSqrt_ofReal_aux hsin u

/-- For every rotation angle $\xi \in (0, \pi)$ and every $u \in \mathbb{R}$, the rotated-branch-cut
Padé approximant $R_{N,\xi}(u)$ converges to the principal complex square root $(1 + u)^{1/2}$. -/
theorem tendsto_rotatedPadeSqrt_ofReal_of_mem_Ioo {ξ : ℝ} (hξ : ξ ∈ Set.Ioo 0 Real.pi) (u : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ rotatedPadeSqrt N ξ (u : ℂ)) Filter.atTop
      (nhds ((1 + (u : ℂ)) ^ ((1 : ℂ) / 2))) := by
  have hsin : Real.sin ξ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hξ.1 hξ.2).ne'
  rcases lt_trichotomy u (-1) with hlt | rfl | hgt
  · have hs : 0 < -1 - u := by linarith
    have hval :
        Complex.exp (Complex.I * (ξ : ℂ) / 2) *
            (Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + (u : ℂ))) ^ ((1 : ℂ) / 2) =
          (1 + (u : ℂ)) ^ ((1 : ℂ) / 2) := by
      have hrew1 :
          Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + (u : ℂ)) =
            ((-1 - u : ℝ) : ℂ) * Complex.exp (((Real.pi - ξ : ℝ) : ℂ) * Complex.I) := by
        have hpi : Complex.exp (((Real.pi - ξ : ℝ) : ℂ) * Complex.I) =
            -Complex.exp (-Complex.I * (ξ : ℂ)) := by
          rw [show ((Real.pi - ξ : ℝ) : ℂ) * Complex.I =
              (Real.pi : ℂ) * Complex.I + (-Complex.I * (ξ : ℂ)) by push_cast; ring,
            Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
        rw [hpi]
        push_cast
        ring
      have hrew2 : (1 : ℂ) + (u : ℂ) = ((-1 - u : ℝ) : ℂ) * (-1 : ℂ) := by push_cast; ring
      have hne1 : ((-1 - u : ℝ) : ℂ) * Complex.exp (((Real.pi - ξ : ℝ) : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (Complex.exp_ne_zero _)
      have hne2 : ((-1 - u : ℝ) : ℂ) * (-1 : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (by norm_num)
      have him1 : -Real.pi < (((Real.pi - ξ : ℝ) : ℂ) * Complex.I).im := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
        linarith [hξ.2, Real.pi_pos]
      have him2 : (((Real.pi - ξ : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
        linarith [hξ.1]
      rw [hrew1, hrew2, Complex.cpow_def_of_ne_zero hne1, Complex.cpow_def_of_ne_zero hne2,
        Complex.log_ofReal_mul hs (Complex.exp_ne_zero _), Complex.log_exp him1 him2,
        Complex.log_ofReal_mul hs (by norm_num), Complex.log_neg_one, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hval]
    exact tendsto_rotatedPadeSqrt_ofReal_aux hsin u
  · have h0 : (1 : ℂ) + ((-1 : ℝ) : ℂ) = 0 := by norm_num
    have hzero1 :
        Complex.exp (Complex.I * (ξ : ℂ) / 2) *
          (Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + ((-1 : ℝ) : ℂ))) ^ ((1 : ℂ) / 2) = 0 := by
      rw [h0, mul_zero, Complex.zero_cpow (by norm_num), mul_zero]
    rw [h0, Complex.zero_cpow (by norm_num), ← hzero1]
    exact tendsto_rotatedPadeSqrt_ofReal_aux hsin (-1)
  · have hr : 0 < 1 + u := by linarith
    have hc_sqrt : (1 + (u : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (1 + u) : ℂ) := by
      have h1u : (1 : ℂ) + (u : ℂ) = ((1 + u : ℝ) : ℂ) := by push_cast; ring
      have hne : ((1 + u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      rw [h1u, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hr.le,
        show (Real.log (1 + u) : ℂ) * (1 / 2) = ((Real.log (1 + u) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, exp_half_log_eq_sqrt hr]
    rw [hc_sqrt]
    exact tendsto_rotatedPadeSqrt_ofReal_of_gt_neg_one
      ⟨(neg_lt_zero.mpr Real.pi_pos).trans hξ.1, hξ.2⟩ hξ.1.ne' hgt

/-- For every negative rotation angle $\xi \in (-\pi, 0)$ and every $u < -1$, the rotated-branch-cut
Padé approximant $R_{N,\xi}(u)$ converges to the lower-bank square root $-i\sqrt{-1 - u}$. -/
theorem tendsto_rotatedPadeSqrt_ofReal_of_neg_Ioo_of_lt_neg_one {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (-Real.pi) 0) {u : ℝ} (hu : u < -1) :
    Filter.Tendsto (fun N : ℕ ↦ rotatedPadeSqrt N ξ (u : ℂ)) Filter.atTop
      (nhds (-Complex.I * (Real.sqrt (-1 - u) : ℂ))) := by
  have hsin : Real.sin ξ ≠ 0 :=
    sin_ne_zero_of_mem_Ioo_neg_pi_pi ⟨hξ.1, hξ.2.trans Real.pi_pos⟩ hξ.2.ne
  have hs : 0 < -1 - u := by linarith
  have hval :
      Complex.exp (Complex.I * (ξ : ℂ) / 2) *
          (Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + (u : ℂ))) ^ ((1 : ℂ) / 2) =
        -Complex.I * (Real.sqrt (-1 - u) : ℂ) := by
    have hrew1 :
        Complex.exp (-Complex.I * (ξ : ℂ)) * (1 + (u : ℂ)) =
          ((-1 - u : ℝ) : ℂ) * Complex.exp (((-Real.pi - ξ : ℝ) : ℂ) * Complex.I) := by
      have hpi : Complex.exp (((-Real.pi - ξ : ℝ) : ℂ) * Complex.I) =
          -Complex.exp (-Complex.I * (ξ : ℂ)) := by
        rw [show ((-Real.pi - ξ : ℝ) : ℂ) * Complex.I =
            -((Real.pi : ℂ) * Complex.I) + (-Complex.I * (ξ : ℂ)) by push_cast; ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, neg_one_mul]
      rw [hpi]
      push_cast
      ring
    have hne1 : ((-1 - u : ℝ) : ℂ) * Complex.exp (((-Real.pi - ξ : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (Complex.exp_ne_zero _)
    have him1 : -Real.pi < (((-Real.pi - ξ : ℝ) : ℂ) * Complex.I).im := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      linarith [hξ.2]
    have him2 : (((-Real.pi - ξ : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      linarith [hξ.1, Real.pi_pos]
    rw [hrew1, Complex.cpow_def_of_ne_zero hne1,
      Complex.log_ofReal_mul hs (Complex.exp_ne_zero _), Complex.log_exp him1 him2,
      ← Complex.exp_add]
    have hexp_split :
        Complex.I * (ξ : ℂ) / 2 +
            ((Real.log (-1 - u) : ℂ) + ((-Real.pi - ξ : ℝ) : ℂ) * Complex.I) * (1 / 2) =
          ((Real.log (-1 - u) / 2 : ℝ) : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp_split, Complex.exp_add, ← Complex.ofReal_exp, exp_half_log_eq_sqrt hs,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [mul_comm]
  rw [← hval]
  exact tendsto_rotatedPadeSqrt_ofReal_aux hsin u

end RotatedBranchCut

end Approximation
