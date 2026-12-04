module

public import PaperLib.Computability.QueryComplexity.GridStaircase
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Three-Dimensional Hitting Series and Walk Green-Kernel Weights

This module formalizes the three-dimensional $3/2$-power hitting-series upper bounds, the $m$-step
truncated Green's function of a walk step family on $[n]^3$, its instantiation on the constant
uniform grid walk step distribution, and the symmetric off-diagonal Green relational adversary
weight matrix with its row-sum and entrywise bounds:
1. Algebraic telescoping upper bounds on the three-dimensional hitting series
   $\sum_{i=0}^{m-1} (i + 1)^{-3/2} \le 3 - 2 / \sqrt{m + 1} \le 3$
   (`QueryComplexity.sum_inv_rpow_three_halves_le_three_sub` and
   `QueryComplexity.sum_inv_rpow_three_halves_le_three`).
2. The $m$-step truncated Green's function `QueryComplexity.threeDimWalkGreenWeight` on $[n]^3$,
   its pointwise upper bounds under $(i + 1)^{-3/2}$ local decay, its total-mass identity
   `QueryComplexity.sum_threeDimWalkGreenWeight`, and the concrete uniform step distribution
   `QueryComplexity.uniformGridWalkStep`.
3. The symmetric off-diagonal Green relational adversary matrix
   `QueryComplexity.threeDimGreenAdversaryWeight` on $[n]^3$, its exact row-sum identity
   `QueryComplexity.sum_threeDimGreenAdversaryWeight_eq`, and its lower, upper, and entrywise
   bounds (`QueryComplexity.sum_threeDimGreenAdversaryWeight_ge`,
   `QueryComplexity.sum_threeDimGreenAdversaryWeight_le`, and
   `QueryComplexity.threeDimGreenAdversaryWeight_le`).

## Main declarations

- `QueryComplexity.sum_inv_rpow_three_halves_le_three_sub`,
  `QueryComplexity.sum_inv_rpow_three_halves_le_three`: sharp telescoping upper bounds
  $\sum_{i=0}^{m-1} (i + 1)^{-3/2} \le 3 - 2 / \sqrt{m + 1} \le 3$ on the three-dimensional
  hitting series.
- `QueryComplexity.threeDimWalkGreenWeight`,
  `QueryComplexity.threeDimWalkGreenWeight_le_three_sub`,
  `QueryComplexity.threeDimWalkGreenWeight_le`, `QueryComplexity.sum_threeDimWalkGreenWeight`:
  the $m$-step truncated Green's function $\mathcal{G}_m(p, y)$ on $[n]^3$, its pointwise decay
  bounds, and its total mass $m$ under step normalization.
- `QueryComplexity.uniformGridWalkStep`, `QueryComplexity.sum_uniformGridWalkStep`,
  `QueryComplexity.sum_threeDimWalkGreenWeight_uniformGridWalkStep`: the constant uniform walk step
  distribution $1 / n^3$ on $[n]^3$ and its normalization and Green's function total mass.
- `QueryComplexity.threeDimGreenAdversaryWeight`,
  `QueryComplexity.sum_threeDimGreenAdversaryWeight_eq`,
  `QueryComplexity.sum_threeDimGreenAdversaryWeight_ge`,
  `QueryComplexity.sum_threeDimGreenAdversaryWeight_le`,
  `QueryComplexity.threeDimGreenAdversaryWeight_le`: the symmetric off-diagonal three-dimensional
  Green adversary weight matrix and its row-sum and entrywise bounds.
-/

@[expose] public section

section ThreeDimGreenKernel

namespace QueryComplexity

private lemma rpow_three_halves_eq_sqrt_pow_three {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = Real.sqrt x ^ 3 := by
  have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) := by norm_num
  rw [h32, Real.rpow_mul hx, Real.rpow_natCast, Real.sqrt_eq_rpow]

private lemma inv_rpow_three_halves_le_two_div_sqrt_sub {x : ℝ} (hx : 0 < x) :
    ((x + 1) ^ (3 / 2 : ℝ))⁻¹ ≤ 2 / Real.sqrt x - 2 / Real.sqrt (x + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  set a := Real.sqrt x
  set b := Real.sqrt (x + 1)
  have ha : 0 < a := Real.sqrt_pos.mpr hx
  have hb : 0 < b := Real.sqrt_pos.mpr hx1
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx.le
  have hb2 : b ^ 2 = x + 1 := Real.sq_sqrt hx1.le
  have hpoly : a * (b + a) ≤ 2 * b ^ 2 * (b - a) * (b + a) := by
    have hdiff : 2 * b ^ 2 * (b - a) * (b + a) = 2 * b ^ 2 * (b ^ 2 - a ^ 2) := by ring
    have hsq : b ^ 2 - a ^ 2 = 1 := by linarith
    rw [hdiff, hsq, mul_one]
    nlinarith
  have hstep : a ≤ 2 * b ^ 2 * (b - a) := le_of_mul_le_mul_right hpoly (by linarith)
  have hab3_pos : 0 < a * b ^ 3 := mul_pos ha (pow_pos hb 3)
  rw [rpow_three_halves_eq_sqrt_pow_three hx1.le, ← one_div]
  have hdiv : 1 / b ^ 3 - (2 / a - 2 / b) = (a - 2 * b ^ 2 * (b - a)) / (a * b ^ 3) := by
    field_simp
  have hle_zero : (a - 2 * b ^ 2 * (b - a)) / (a * b ^ 3) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hab3_pos.le
  linarith

private lemma sum_range_succ_inv_rpow_three_halves_le (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (((i : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ ≤
      3 - 2 / Real.sqrt ((m : ℝ) + 1) := by
  induction m with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
      zero_add, Real.one_rpow, inv_one, Real.sqrt_one, div_one]
    norm_num
  | succ m ih =>
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 := by
      push_cast
      ring
    rw [Finset.sum_range_succ, hcast]
    linarith [inv_rpow_three_halves_le_two_div_sqrt_sub (by positivity : (0 : ℝ) < (m : ℝ) + 1)]

/-- For every horizon $m \in \mathbb{N}$, the hitting series $\sum_{i=0}^{m-1} (i + 1)^{-3/2}$ is
bounded above by $3 - 2 / \sqrt{m + 1}$. -/
theorem sum_inv_rpow_three_halves_le_three_sub (m : ℕ) :
    ∑ i ∈ Finset.range m, (((i : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ ≤ 3 - 2 / Real.sqrt ((m : ℝ) + 1) :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
    fun _ _ _ ↦ by positivity).trans (sum_range_succ_inv_rpow_three_halves_le m)

/-- For every horizon $m \in \mathbb{N}$, the hitting series $\sum_{i=0}^{m-1} (i + 1)^{-3/2}$ is at
most $3$. -/
theorem sum_inv_rpow_three_halves_le_three (m : ℕ) :
    ∑ i ∈ Finset.range m, (((i : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ ≤ 3 := by
  linarith [sum_inv_rpow_three_halves_le_three_sub m,
    (by positivity : 0 ≤ 2 / Real.sqrt ((m : ℝ) + 1))]

/-- The $m$-step truncated Green's function $\mathcal{G}_m(p, y) = \sum_{i=0}^{m-1} p(i + 1, y)$ of
a three-dimensional grid walk $p$ at vertex $y \in [n]^3$. -/
noncomputable def threeDimWalkGreenWeight {n : ℕ} (p : ℕ → GridVertex 3 n → ℝ) (m : ℕ)
    (y : GridVertex 3 n) : ℝ :=
  ∑ i ∈ Finset.range m, p (i + 1) y

/-- Definitional equality for `QueryComplexity.threeDimWalkGreenWeight`. -/
lemma threeDimWalkGreenWeight_def {n : ℕ} (p : ℕ → GridVertex 3 n → ℝ) (m : ℕ)
    (y : GridVertex 3 n) :
    threeDimWalkGreenWeight p m y = ∑ i ∈ Finset.range m, p (i + 1) y :=
  rfl

/-- The $0$-step truncated Green's function vanishes everywhere. -/
@[simp, grind =]
lemma threeDimWalkGreenWeight_zero {n : ℕ} (p : ℕ → GridVertex 3 n → ℝ) (y : GridVertex 3 n) :
    threeDimWalkGreenWeight p 0 y = 0 := by
  simp only [threeDimWalkGreenWeight, Finset.range_zero, Finset.sum_empty]

/-- Unrolling the $(m + 1)$-step truncated Green's function adds the $(m + 1)$-st step weight. -/
@[simp, grind =]
lemma threeDimWalkGreenWeight_succ {n : ℕ} (p : ℕ → GridVertex 3 n → ℝ) (m : ℕ)
    (y : GridVertex 3 n) :
    threeDimWalkGreenWeight p (m + 1) y = threeDimWalkGreenWeight p m y + p (m + 1) y := by
  rw [threeDimWalkGreenWeight_def, threeDimWalkGreenWeight_def, Finset.sum_range_succ]

/-- For any non-negative walk step family $p$, the $m$-step truncated Green's function is
non-negative at every vertex $y \in [n]^3$. -/
lemma threeDimWalkGreenWeight_nonneg {n : ℕ} {p : ℕ → GridVertex 3 n → ℝ}
    (hp : ∀ i y, 0 ≤ p (i + 1) y) (m : ℕ) (y : GridVertex 3 n) :
    0 ≤ threeDimWalkGreenWeight p m y :=
  Finset.sum_nonneg fun i _ ↦ hp i y

/-- If $l \ge 1$, $c_L \ge 0$, and $p(i + 1, y) \le (c_L / l^3)(i + 1)^{-3/2}$ for all $i < m$,
then $\mathcal{G}_m(p, y) \le (3 - 2 / \sqrt{m + 1})(c_L / l^3)$. -/
theorem threeDimWalkGreenWeight_le_three_sub {n l m : ℕ} {p : ℕ → GridVertex 3 n → ℝ} {cL : ℝ}
    (hl : 1 ≤ l) (hcL : 0 ≤ cL)
    (hstep : ∀ i < m, ∀ y : GridVertex 3 n,
      p (i + 1) y ≤ (cL / (l : ℝ) ^ 3) * (((i : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹)
    (y : GridVertex 3 n) :
    threeDimWalkGreenWeight p m y ≤
      (3 - 2 / Real.sqrt ((m : ℝ) + 1)) * (cL / (l : ℝ) ^ 3) := by
  rw [threeDimWalkGreenWeight_def]
  refine (Finset.sum_le_sum fun i hi ↦ hstep i (Finset.mem_range.mp hi) y).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_inv_rpow_three_halves_le_three_sub m)
    (div_nonneg hcL (pow_pos (Nat.cast_pos.mpr hl) 3).le)

/-- If $l \ge 1$, $c_L \ge 0$, and $p(i + 1, y) \le (c_L / l^3)(i + 1)^{-3/2}$ for all $i < m$,
then $\mathcal{G}_m(p, y) \le 3 (c_L / l^3)$. -/
theorem threeDimWalkGreenWeight_le {n l m : ℕ} {p : ℕ → GridVertex 3 n → ℝ} {cL : ℝ}
    (hl : 1 ≤ l) (hcL : 0 ≤ cL)
    (hstep : ∀ i < m, ∀ y : GridVertex 3 n,
      p (i + 1) y ≤ (cL / (l : ℝ) ^ 3) * (((i : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹)
    (y : GridVertex 3 n) :
    threeDimWalkGreenWeight p m y ≤ 3 * (cL / (l : ℝ) ^ 3) := by
  have hsub_le : 3 - 2 / Real.sqrt ((m : ℝ) + 1) ≤ 3 := by
    linarith [(by positivity : 0 ≤ 2 / Real.sqrt ((m : ℝ) + 1))]
  exact (threeDimWalkGreenWeight_le_three_sub hl hcL hstep y).trans
    (mul_le_mul_of_nonneg_right hsub_le (div_nonneg hcL (pow_pos (Nat.cast_pos.mpr hl) 3).le))

/-- If each step distribution $p(i + 1, \cdot)$ for $i < m$ sums to $1$ over $[n]^3$, then the
total mass of $\mathcal{G}_m(p, \cdot)$ over $[n]^3$ equals $m$. -/
theorem sum_threeDimWalkGreenWeight {n m : ℕ} {p : ℕ → GridVertex 3 n → ℝ}
    (hsum : ∀ i < m, ∑ y : GridVertex 3 n, p (i + 1) y = 1) :
    ∑ y : GridVertex 3 n, threeDimWalkGreenWeight p m y = (m : ℝ) := by
  simp_rw [threeDimWalkGreenWeight_def]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i hi ↦ hsum i (Finset.mem_range.mp hi),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- The constant uniform walk step distribution $p_{\mathrm{unif}}(i, y) = 1 / n^3$ on $[n]^3$
(evaluating to $0$ when $n = 0$). -/
noncomputable def uniformGridWalkStep (n : ℕ) : ℕ → GridVertex 3 n → ℝ :=
  fun _ _ ↦ 1 / ((n : ℝ) ^ 3)

/-- Definitional equality for `QueryComplexity.uniformGridWalkStep`. -/
lemma uniformGridWalkStep_def (n : ℕ) :
    uniformGridWalkStep n = fun _ _ ↦ 1 / ((n : ℝ) ^ 3) :=
  rfl

/-- Evaluation of `QueryComplexity.uniformGridWalkStep` at any step and vertex. -/
@[simp, grind =]
lemma uniformGridWalkStep_apply (n i : ℕ) (y : GridVertex 3 n) :
    uniformGridWalkStep n i y = 1 / ((n : ℝ) ^ 3) :=
  rfl

/-- Every entry of `QueryComplexity.uniformGridWalkStep` is non-negative. -/
lemma uniformGridWalkStep_nonneg (n i : ℕ) (y : GridVertex 3 n) :
    0 ≤ uniformGridWalkStep n i y := by
  rw [uniformGridWalkStep_apply]
  positivity

/-- For $n \ge 1$ and every step $i \in \mathbb{N}$, `QueryComplexity.uniformGridWalkStep` sums to
$1$ over $[n]^3$. -/
lemma sum_uniformGridWalkStep {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ∑ y : GridVertex 3 n, uniformGridWalkStep n i y = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_congr rfl fun y _ ↦ uniformGridWalkStep_apply n i y, Finset.sum_const,
    Finset.card_univ, GridVertex.card, nsmul_eq_mul, Nat.cast_pow,
    mul_one_div_cancel (pow_ne_zero 3 hn0)]

/-- For $n \ge 1$, the $m$-step truncated Green's function of
`QueryComplexity.uniformGridWalkStep` has total mass $m$ over $[n]^3$. -/
theorem sum_threeDimWalkGreenWeight_uniformGridWalkStep {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ y : GridVertex 3 n, threeDimWalkGreenWeight (uniformGridWalkStep n) m y = (m : ℝ) :=
  sum_threeDimWalkGreenWeight fun i _ ↦ sum_uniformGridWalkStep hn (i + 1)

/-- The symmetric off-diagonal three-dimensional Green relational adversary weight matrix on
$[n]^3$, equal to $0$ on the diagonal and $\frac{1}{2}(\mathcal{G}_m(p, z - y) +
\mathcal{G}_m(p, y - z))$ for $y \ne z$. -/
noncomputable def threeDimGreenAdversaryWeight {n : ℕ} (p : ℕ → GridVertex 3 n → ℝ)
    (m : ℕ) (y z : GridVertex 3 n) : ℝ :=
  if y = z then 0 else
    (threeDimWalkGreenWeight p m (z - y) + threeDimWalkGreenWeight p m (y - z)) / 2

/-- Definitional equality for `QueryComplexity.threeDimGreenAdversaryWeight`. -/
lemma threeDimGreenAdversaryWeight_def {n : ℕ} (p : ℕ → GridVertex 3 n → ℝ) (m : ℕ) :
    threeDimGreenAdversaryWeight p m = fun y z ↦
      if y = z then 0 else
        (threeDimWalkGreenWeight p m (z - y) + threeDimWalkGreenWeight p m (y - z)) / 2 :=
  rfl

/-- On the diagonal $y = z$, `QueryComplexity.threeDimGreenAdversaryWeight` vanishes. -/
@[simp, grind =]
lemma threeDimGreenAdversaryWeight_self {n : ℕ} (p : ℕ → GridVertex 3 n → ℝ) (m : ℕ)
    (y : GridVertex 3 n) : threeDimGreenAdversaryWeight p m y y = 0 := by
  simp only [threeDimGreenAdversaryWeight, ↓reduceIte]

/-- Off the diagonal ($y \ne z$), `QueryComplexity.threeDimGreenAdversaryWeight` evaluates to
$\frac{1}{2}(\mathcal{G}_m(p, z - y) + \mathcal{G}_m(p, y - z))$. -/
@[simp, grind =]
lemma threeDimGreenAdversaryWeight_of_ne {n : ℕ} (p : ℕ → GridVertex 3 n → ℝ) (m : ℕ)
    {y z : GridVertex 3 n} (hne : y ≠ z) :
    threeDimGreenAdversaryWeight p m y z =
      (threeDimWalkGreenWeight p m (z - y) + threeDimWalkGreenWeight p m (y - z)) / 2 := by
  simp only [threeDimGreenAdversaryWeight, hne, ↓reduceIte]

/-- Symmetry of the three-dimensional Green adversary weight matrix. -/
lemma threeDimGreenAdversaryWeight_comm {n : ℕ} (p : ℕ → GridVertex 3 n → ℝ) (m : ℕ)
    (y z : GridVertex 3 n) :
    threeDimGreenAdversaryWeight p m y z = threeDimGreenAdversaryWeight p m z y := by
  by_cases h : y = z
  · subst h
    rfl
  · rw [threeDimGreenAdversaryWeight_of_ne p m h,
      threeDimGreenAdversaryWeight_of_ne p m (Ne.symm h), add_comm]

/-- For any non-negative walk step family $p$, every entry of
`QueryComplexity.threeDimGreenAdversaryWeight` is non-negative. -/
lemma threeDimGreenAdversaryWeight_nonneg {n : ℕ} {p : ℕ → GridVertex 3 n → ℝ}
    (hp : ∀ i y, 0 ≤ p (i + 1) y) (m : ℕ) (y z : GridVertex 3 n) :
    0 ≤ threeDimGreenAdversaryWeight p m y z := by
  by_cases h : y = z
  · subst h
    simp
  · rw [threeDimGreenAdversaryWeight_of_ne p m h]
    exact div_nonneg (add_nonneg (threeDimWalkGreenWeight_nonneg hp m (z - y))
      (threeDimWalkGreenWeight_nonneg hp m (y - z))) (by norm_num)

/-- When $n \ge 1$ and each step distribution $p(i + 1, \cdot)$ for $i < m$ sums to $1$, every row
of `QueryComplexity.threeDimGreenAdversaryWeight` sums to $m - \mathcal{G}_m(p, 0)$. -/
lemma sum_threeDimGreenAdversaryWeight_eq {n m : ℕ} [NeZero n] {p : ℕ → GridVertex 3 n → ℝ}
    (hsum : ∀ i < m, ∑ y : GridVertex 3 n, p (i + 1) y = 1) (y : GridVertex 3 n) :
    ∑ z : GridVertex 3 n, threeDimGreenAdversaryWeight p m y z =
      (m : ℝ) - threeDimWalkGreenWeight p m 0 := by
  have hsum_sub : ∑ z : GridVertex 3 n, threeDimWalkGreenWeight p m (z - y) = (m : ℝ) :=
    ((Equiv.subRight y).sum_comp (threeDimWalkGreenWeight p m)).trans
      (sum_threeDimWalkGreenWeight hsum)
  have hsum_sub' : ∑ z : GridVertex 3 n, threeDimWalkGreenWeight p m (y - z) = (m : ℝ) :=
    ((Equiv.subLeft y).sum_comp (threeDimWalkGreenWeight p m)).trans
      (sum_threeDimWalkGreenWeight hsum)
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun z : GridVertex 3 n ↦
      (threeDimWalkGreenWeight p m (z - y) + threeDimWalkGreenWeight p m (y - z)) / 2)
    (Finset.mem_univ y)
  have herase : ∑ z ∈ Finset.univ.erase y,
      (threeDimWalkGreenWeight p m (z - y) + threeDimWalkGreenWeight p m (y - z)) / 2 =
      ∑ z : GridVertex 3 n, threeDimGreenAdversaryWeight p m y z := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y), threeDimGreenAdversaryWeight_self, add_zero]
    exact Finset.sum_congr rfl fun z hz ↦
      (threeDimGreenAdversaryWeight_of_ne p m (Finset.mem_erase.mp hz).1.symm).symm
  have hfull : ∑ z : GridVertex 3 n,
      (threeDimWalkGreenWeight p m (z - y) + threeDimWalkGreenWeight p m (y - z)) / 2 =
        (m : ℝ) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hsum_sub, hsum_sub']
    ring
  have hdiag : (threeDimWalkGreenWeight p m (y - y) + threeDimWalkGreenWeight p m (y - y)) / 2 =
      threeDimWalkGreenWeight p m 0 := by
    rw [sub_self]
    ring
  linarith [hsplit, herase, hfull, hdiag]

/-- For $l \ge 1$, $c_L \ge 0$, and a normalized walk $p$ obeying the decay bound
$p(i + 1, y) \le (c_L / l^3)(i + 1)^{-3/2}$, every row sum of
`QueryComplexity.threeDimGreenAdversaryWeight` at $y \in [n]^3$ is at least $m - 3 (c_L / l^3)$. -/
theorem sum_threeDimGreenAdversaryWeight_ge {n l m : ℕ} {p : ℕ → GridVertex 3 n → ℝ}
    {cL : ℝ} (hl : 1 ≤ l) (hcL : 0 ≤ cL) (hsum : ∀ i < m, ∑ y : GridVertex 3 n, p (i + 1) y = 1)
    (hstep : ∀ i < m, ∀ y : GridVertex 3 n,
      p (i + 1) y ≤ (cL / (l : ℝ) ^ 3) * (((i : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹)
    (y : GridVertex 3 n) :
    (m : ℝ) - 3 * (cL / (l : ℝ) ^ 3) ≤
      ∑ z : GridVertex 3 n, threeDimGreenAdversaryWeight p m y z := by
  have : NeZero n := ⟨(y 0).pos.ne'⟩
  rw [sum_threeDimGreenAdversaryWeight_eq hsum y]
  exact sub_le_sub_left (threeDimWalkGreenWeight_le hl hcL hstep 0) (m : ℝ)

/-- For any normalized non-negative walk $p$, every row sum of
`QueryComplexity.threeDimGreenAdversaryWeight` at $y \in [n]^3$ is at most $m$. -/
theorem sum_threeDimGreenAdversaryWeight_le {n m : ℕ} {p : ℕ → GridVertex 3 n → ℝ}
    (hp : ∀ i y, 0 ≤ p (i + 1) y) (hsum : ∀ i < m, ∑ y : GridVertex 3 n, p (i + 1) y = 1)
    (y : GridVertex 3 n) :
    ∑ z : GridVertex 3 n, threeDimGreenAdversaryWeight p m y z ≤ (m : ℝ) := by
  have : NeZero n := ⟨(y 0).pos.ne'⟩
  rw [sum_threeDimGreenAdversaryWeight_eq hsum y]
  exact sub_le_self (m : ℝ) (threeDimWalkGreenWeight_nonneg hp m 0)

/-- For $l \ge 1$, $c_L \ge 0$, and a walk $p$ obeying $p(i + 1, y) \le (c_L / l^3)(i + 1)^{-3/2}$
for $i < m$, every entry of `QueryComplexity.threeDimGreenAdversaryWeight` is at most
$3 (c_L / l^3)$. -/
theorem threeDimGreenAdversaryWeight_le {n l m : ℕ} {p : ℕ → GridVertex 3 n → ℝ}
    {cL : ℝ} (hl : 1 ≤ l) (hcL : 0 ≤ cL)
    (hstep : ∀ i < m, ∀ y : GridVertex 3 n,
      p (i + 1) y ≤ (cL / (l : ℝ) ^ 3) * (((i : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹)
    (y z : GridVertex 3 n) :
    threeDimGreenAdversaryWeight p m y z ≤ 3 * (cL / (l : ℝ) ^ 3) := by
  by_cases h : y = z
  · subst h
    rw [threeDimGreenAdversaryWeight_self]
    exact mul_nonneg (by norm_num) (div_nonneg hcL (pow_pos (Nat.cast_pos.mpr hl) 3).le)
  · rw [threeDimGreenAdversaryWeight_of_ne p m h]
    linarith [threeDimWalkGreenWeight_le hl hcL hstep (z - y),
      threeDimWalkGreenWeight_le hl hcL hstep (y - z)]

end QueryComplexity

end ThreeDimGreenKernel
