module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.NumberTheory.Harmonic.OddHarmonic

/-!
# Two-Variable Hurwitz–Euler Double Series and Partial Fractions

This module develops Fubini–Tonelli summation interchange and Cauchy shift reindexing identities for
nonnegative double series, introduces the two-variable Hurwitz–Euler double series
$W_{x,y}(a, b) = \sum_{j=0}^\infty \sum_{r=0}^\infty \frac{1}{x_j^a (x_j + y_r)^b}$
(`Harmonic.hurwitzDoubleSum`) for sequences $x, y : \mathbb{N} \to \mathbb{R}$, establishes row,
column, and outer summability together with strict positivity under the linear growth bounds
$x_j \ge j + 1$ and $y_r \ge r + 1$ for $a \ge 1$ and $b \ge 2$, and proves the product
decomposition and binomial partial-fraction expansion of $W_{x,y}(a, b)$, following.

## Main declarations

- `Harmonic.summable_tsum_fst_of_nonneg`, `Harmonic.tsum_comm_of_nonneg`,
  `Harmonic.tsum_mul_shift_eq_tsum_sum_range`, `Harmonic.tsum_mul_shift_succ_eq_tsum_sum_range`:
  Tonelli summation interchange and Cauchy shift identities for nonnegative series
- `Harmonic.hurwitzDoubleSum`, `Harmonic.hurwitzDoubleSum_const_mul`: two-variable Hurwitz–Euler
  double series $W_{x,y}(a, b)$ and its homogeneous scaling law
- `Harmonic.summable_inv_pow_of_nat_add_one_le`, `Harmonic.summable_hurwitzDoubleSum_right`,
  `Harmonic.summable_hurwitzDoubleSum_left`, `Harmonic.summable_hurwitzDoubleSum_outer`,
  `Harmonic.hurwitzDoubleSum_pos`: row, column, and outer summability and strict positivity under
  linear lower bounds
- `Harmonic.tsum_inv_pow_mul_tsum_inv_pow_eq`, `Harmonic.hurwitzDoubleSum_eq_head_add_sum`:
  product decomposition and binomial partial-fraction expansion of `Harmonic.hurwitzDoubleSum`
-/

@[expose] public section

namespace Harmonic

open Finset

/-! ### Tonelli Interchange and Cauchy Shift Identities -/

/-- For a nonnegative family $f : \iota \to \kappa \to \mathbb{R}$, if every row $j \mapsto f(i, j)$
is summable and the outer series $i \mapsto \sum_j f(i, j)$ is summable, then the swapped outer
series $j \mapsto \sum_i f(i, j)$ is summable. -/
theorem summable_tsum_fst_of_nonneg {ι κ : Type*} {f : ι → κ → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (h₁ : ∀ i, Summable (f i)) (h_outer : Summable (fun i : ι ↦ ∑' j : κ, f i j)) :
    Summable (fun j : κ ↦ ∑' i : ι, f i j) := by
  let swapSigma : (Σ _ : κ, ι) ≃ (Σ _ : ι, κ) :=
    ⟨fun z ↦ ⟨z.2, z.1⟩, fun z ↦ ⟨z.2, z.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsigma : Summable (fun z : Σ _ : κ, ι ↦ f z.2 z.1) :=
    swapSigma.summable_iff.mpr
      ((summable_sigma_of_nonneg (β := fun _ : ι ↦ κ) fun z ↦ hf z.1 z.2).mpr ⟨h₁, h_outer⟩)
  exact ((summable_sigma_of_nonneg (β := fun _ : κ ↦ ι) fun z ↦ hf z.2 z.1).mp hsigma).2

/-- Fubini–Tonelli interchange for a nonnegative family $f : \iota \to \kappa \to \mathbb{R}$: if
every row $j \mapsto f(i, j)$ is summable and the outer series $i \mapsto \sum_j f(i, j)$ is
summable, then $\sum_i \sum_j f(i, j) = \sum_j \sum_i f(i, j)$. -/
theorem tsum_comm_of_nonneg {ι κ : Type*} {f : ι → κ → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (h₁ : ∀ i, Summable (f i)) (h_outer : Summable (fun i : ι ↦ ∑' j : κ, f i j)) :
    (∑' i : ι, ∑' j : κ, f i j) = ∑' j : κ, ∑' i : ι, f i j := by
  let swapSigma : (Σ _ : κ, ι) ≃ (Σ _ : ι, κ) :=
    ⟨fun z ↦ ⟨z.2, z.1⟩, fun z ↦ ⟨z.2, z.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsigma : Summable (fun z : Σ _ : ι, κ ↦ f z.1 z.2) :=
    (summable_sigma_of_nonneg (β := fun _ : ι ↦ κ) fun z ↦ hf z.1 z.2).mpr ⟨h₁, h_outer⟩
  have hsigma' : Summable (fun z : Σ _ : κ, ι ↦ f z.2 z.1) :=
    swapSigma.summable_iff.mpr hsigma
  have h₂ : ∀ j, Summable (fun i ↦ f i j) :=
    ((summable_sigma_of_nonneg (β := fun _ : κ ↦ ι) fun z ↦ hf z.2 z.1).mp hsigma').1
  rw [← hsigma.tsum_sigma' h₁, ← hsigma'.tsum_sigma' h₂, ← swapSigma.tsum_eq]
  rfl

/-- Cauchy-shift identity for nonnegative sequences $u, v : \mathbb{N} \to \mathbb{R}$: if every
shifted series $\sum_{r=0}^\infty u(j)\,v(j + r)$ is summable and the diagonal series
$\sum_{k=0}^\infty \bigl(\sum_{j=0}^k u(j)\bigr) v(k)$ is summable, then
$\sum_{j=0}^\infty \sum_{r=0}^\infty u(j)\,v(j + r) =
\sum_{k=0}^\infty \bigl(\sum_{j=0}^k u(j)\bigr) v(k)$. -/
theorem tsum_mul_shift_eq_tsum_sum_range {u v : ℕ → ℝ}
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ k, 0 ≤ v k)
    (hsum_r : ∀ j, Summable (fun r : ℕ ↦ u j * v (j + r)))
    (hk_sum : Summable (fun k : ℕ ↦ (∑ j ∈ range (k + 1), u j) * v k)) :
    (∑' j : ℕ, ∑' r : ℕ, u j * v (j + r)) =
      ∑' k : ℕ, (∑ j ∈ range (k + 1), u j) * v k := by
  let e : (Σ k : ℕ, Fin (k + 1)) ≃ (Σ _ : ℕ, ℕ) :=
    { toFun := fun z ↦ ⟨z.2.val, z.1 - z.2.val⟩
      invFun := fun z ↦ ⟨z.1 + z.2, ⟨z.1, Nat.lt_succ_of_le (Nat.le_add_right z.1 z.2)⟩⟩
      left_inv := fun ⟨k, j⟩ ↦ by
        dsimp; have hfst : j.val + (k - j.val) = k := by have := j.isLt; omega
        exact Sigma.ext hfst ((Fin.heq_ext_iff (by congr 1)).mpr rfl)
      right_inv := fun ⟨j, r⟩ ↦ Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left j r)) }
  let F : (Σ _ : ℕ, ℕ) → ℝ := fun z ↦ u z.1 * v (z.1 + z.2)
  have hfib : ∀ k : ℕ, (∑' j : Fin (k + 1), F (e ⟨k, j⟩)) =
      (∑ j ∈ range (k + 1), u j) * v k := fun k ↦ by
    rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    have hkj : j.val + (k - j.val) = k := by have := j.isLt; omega
    change u j.val * v (j.val + (k - j.val)) = u j.val * v k
    rw [hkj]
  have hsigma_e : Summable (F ∘ e) :=
    (summable_sigma_of_nonneg fun z ↦ by dsimp [F, e]; exact mul_nonneg (hu _) (hv _)).mpr
      ⟨fun k ↦ (hasSum_fintype _).summable, hk_sum.congr fun k ↦ (hfib k).symm⟩
  have hsigma_e' : Summable (fun z ↦ F (e z)) := hsigma_e
  rw [← (e.summable_iff.mp hsigma_e).tsum_sigma' hsum_r, ← e.tsum_eq (f := F),
    hsigma_e'.tsum_sigma' (fun k ↦ (hasSum_fintype _).summable)]
  exact tsum_congr hfib

/-- Strict Cauchy-shift identity for nonnegative sequences $u, v : \mathbb{N} \to \mathbb{R}$: if
every shifted series $\sum_{r=0}^\infty u(j)\,v(j + r + 1)$ is summable and the strict diagonal
series $\sum_{k=0}^\infty \bigl(\sum_{j=0}^{k-1} u(j)\bigr) v(k)$ is summable, then
$\sum_{j=0}^\infty \sum_{r=0}^\infty u(j)\,v(j + r + 1) =
\sum_{k=0}^\infty \bigl(\sum_{j=0}^{k-1} u(j)\bigr) v(k)$. -/
theorem tsum_mul_shift_succ_eq_tsum_sum_range {u v : ℕ → ℝ}
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ k, 0 ≤ v k)
    (hsum_r : ∀ j, Summable (fun r : ℕ ↦ u j * v (j + r + 1)))
    (hk_sum : Summable (fun k : ℕ ↦ (∑ j ∈ range k, u j) * v k)) :
    (∑' j : ℕ, ∑' r : ℕ, u j * v (j + r + 1)) = ∑' k : ℕ, (∑ j ∈ range k, u j) * v k := by
  rw [tsum_mul_shift_eq_tsum_sum_range hu (fun k ↦ hv (k + 1)) hsum_r
    (hk_sum.comp_injective (add_left_injective 1)), hk_sum.tsum_eq_zero_add]
  simp

/-! ### Two-Variable Hurwitz–Euler Double Series -/

/-- For sequences $x, y : \mathbb{N} \to \mathbb{R}$ and exponents $a, b \in \mathbb{N}$, the
two-variable Hurwitz–Euler double series is
$W_{x,y}(a, b) = \sum_{j=0}^\infty \sum_{r=0}^\infty \frac{1}{x_j^a (x_j + y_r)^b}$. -/
noncomputable def hurwitzDoubleSum (x y : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑' j : ℕ, ∑' r : ℕ, 1 / (x j ^ a * (x j + y r) ^ b)

/-- Unfolding equation for `Harmonic.hurwitzDoubleSum`. -/
lemma hurwitzDoubleSum_def (x y : ℕ → ℝ) (a b : ℕ) :
    hurwitzDoubleSum x y a b = ∑' j : ℕ, ∑' r : ℕ, 1 / (x j ^ a * (x j + y r) ^ b) := rfl

/-- Homogeneous scaling of `Harmonic.hurwitzDoubleSum`: for every $c \in \mathbb{R}$,
$W_{cx,cy}(a, b) = \frac{1}{c^{a+b}} W_{x,y}(a, b)$. -/
@[simp]
theorem hurwitzDoubleSum_const_mul (c : ℝ) (x y : ℕ → ℝ) (a b : ℕ) :
    hurwitzDoubleSum (fun j ↦ c * x j) (fun r ↦ c * y r) a b =
      1 / c ^ (a + b) * hurwitzDoubleSum x y a b := by
  have hterm : ∀ j r : ℕ, 1 / ((c * x j) ^ a * (c * x j + c * y r) ^ b) =
      1 / c ^ (a + b) * (1 / (x j ^ a * (x j + y r) ^ b)) := fun j r ↦ by
    rw [one_div_mul_one_div, pow_add, mul_pow, ← mul_add, mul_pow]
    congr 1; ring
  simp_rw [hurwitzDoubleSum_def, hterm, tsum_mul_left]

/-! ### Summability and Partial-Fraction Decompositions -/

/-- For a sequence $x : \mathbb{N} \to \mathbb{R}$ satisfying $x_j \ge j + 1$ and every natural
number $s \ge 2$, $\sum_{j=0}^\infty x_j^{-s}$ is summable. -/
theorem summable_inv_pow_of_nat_add_one_le {x : ℕ → ℝ} (hx : ∀ j : ℕ, (j : ℝ) + 1 ≤ x j)
    {s : ℕ} (hs : 2 ≤ s) : Summable (fun j : ℕ ↦ 1 / x j ^ s) := by
  refine Summable.of_nonneg_of_le
    (fun j ↦ by have := lt_of_lt_of_le (by positivity) (hx j); positivity)
    (fun j ↦ ?_) (summable_one_div_nat_add_one_pow hs)
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  gcongr; exact hx j

private lemma one_div_pow_mul_add_pow_nonneg {x y : ℕ → ℝ}
    (hx : ∀ j : ℕ, (j : ℝ) + 1 ≤ x j) (hy : ∀ r : ℕ, (r : ℝ) + 1 ≤ y r)
    (a b j r : ℕ) : 0 ≤ 1 / (x j ^ a * (x j + y r) ^ b) := by
  have := lt_of_lt_of_le (by positivity) (hx j)
  have := lt_of_lt_of_le (by positivity) (hy r)
  positivity

private lemma summable_nat_add_one_rpow_neg_three_halves :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
  simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    ((Real.summable_nat_rpow (p := -(3 / 2 : ℝ))).mpr (by norm_num)).comp_injective
      (add_left_injective 1)

private lemma hurwitzDoubleSum_term_le {x y : ℕ → ℝ}
    (hx : ∀ j : ℕ, (j : ℝ) + 1 ≤ x j) (hy : ∀ r : ℕ, (r : ℝ) + 1 ≤ y r)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (j r : ℕ) :
    1 / (x j ^ a * (x j + y r) ^ b) ≤
      ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * ((r : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  let u : ℝ := (j : ℝ) + 1
  let v : ℝ := (r : ℝ) + 1
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hv0 : 0 < v := by dsimp [v]; positivity
  have hu1 : 1 ≤ x j := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) j]) (hx j)
  have hxa : u ≤ x j ^ a := le_trans (hx j) (le_self_pow₀ hu1 (by omega))
  have hxyb : (u + v) ^ 2 ≤ (x j + y r) ^ b :=
    le_trans (by have := hx j; have := hy r; gcongr)
      (pow_le_pow_right₀ (by linarith [hx j, hy r]) hb)
  have hpoly : (u * v) ^ 3 ≤ (u * (u + v) ^ 2) ^ 2 := by
    have hnn : 0 ≤ u ^ 6 + 4 * u ^ 5 * v + 6 * u ^ 4 * v ^ 2 + 3 * u ^ 3 * v ^ 3 +
        u ^ 2 * v ^ 4 := by dsimp [u, v]; positivity
    have hid : (u * (u + v) ^ 2) ^ 2 - (u * v) ^ 3 =
        u ^ 6 + 4 * u ^ 5 * v + 6 * u ^ 4 * v ^ 2 + 3 * u ^ 3 * v ^ 3 + u ^ 2 * v ^ 4 := by ring
    linarith
  have hrpow : (u * v) ^ (3 / 2 : ℝ) ≤ u * (u + v) ^ 2 := by
    have hsq := Real.rpow_le_rpow (by positivity) hpoly (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hsq
    norm_num at hsq; exact hsq
  have hprod_le : (u * v) ^ (3 / 2 : ℝ) ≤ x j ^ a * (x j + y r) ^ b :=
    le_trans hrpow (mul_le_mul hxa hxyb (sq_nonneg _) (hu0.le.trans hxa))
  calc 1 / (x j ^ a * (x j + y r) ^ b)
      ≤ 1 / (u * v) ^ (3 / 2 : ℝ) := one_div_le_one_div_of_le (by positivity) hprod_le
    _ = u ^ (-(3 / 2 : ℝ)) * v ^ (-(3 / 2 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg (by positivity), Real.mul_rpow hu0.le hv0.le]

/-- Summability of each row of `Harmonic.hurwitzDoubleSum` when $x_j \ge j + 1$, $y_r \ge r + 1$,
$a \ge 1$, and $b \ge 2$. -/
theorem summable_hurwitzDoubleSum_right {x y : ℕ → ℝ}
    (hx : ∀ j : ℕ, (j : ℝ) + 1 ≤ x j) (hy : ∀ r : ℕ, (r : ℝ) + 1 ≤ y r)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (j : ℕ) :
    Summable (fun r : ℕ ↦ 1 / (x j ^ a * (x j + y r) ^ b)) :=
  Summable.of_nonneg_of_le (one_div_pow_mul_add_pow_nonneg hx hy a b j)
    (hurwitzDoubleSum_term_le hx hy ha hb j)
    (summable_nat_add_one_rpow_neg_three_halves.mul_left _)

/-- Summability of each column of `Harmonic.hurwitzDoubleSum` when $x_j \ge j + 1$, $y_r \ge r + 1$,
$a \ge 1$, and $b \ge 2$. -/
theorem summable_hurwitzDoubleSum_left {x y : ℕ → ℝ}
    (hx : ∀ j : ℕ, (j : ℝ) + 1 ≤ x j) (hy : ∀ r : ℕ, (r : ℝ) + 1 ≤ y r)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (r : ℕ) :
    Summable (fun j : ℕ ↦ 1 / (x j ^ a * (x j + y r) ^ b)) :=
  Summable.of_nonneg_of_le (fun j ↦ one_div_pow_mul_add_pow_nonneg hx hy a b j r)
    (fun j ↦ hurwitzDoubleSum_term_le hx hy ha hb j r)
    (summable_nat_add_one_rpow_neg_three_halves.mul_right _)

/-- Summability of the outer series of `Harmonic.hurwitzDoubleSum` when $x_j \ge j + 1$,
$y_r \ge r + 1$, $a \ge 1$, and $b \ge 2$. -/
theorem summable_hurwitzDoubleSum_outer {x y : ℕ → ℝ}
    (hx : ∀ j : ℕ, (j : ℝ) + 1 ≤ x j) (hy : ∀ r : ℕ, (r : ℝ) + 1 ≤ y r)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    Summable (fun j : ℕ ↦ ∑' r : ℕ, 1 / (x j ^ a * (x j + y r) ^ b)) := by
  refine Summable.of_nonneg_of_le
    (fun j ↦ tsum_nonneg (one_div_pow_mul_add_pow_nonneg hx hy a b j))
    (fun j ↦ ?_)
    (summable_nat_add_one_rpow_neg_three_halves.mul_right
      (∑' r : ℕ, ((r : ℝ) + 1) ^ (-(3 / 2 : ℝ))))
  rw [← tsum_mul_left]
  exact (summable_hurwitzDoubleSum_right hx hy ha hb j).tsum_le_tsum
    (hurwitzDoubleSum_term_le hx hy ha hb j)
    (summable_nat_add_one_rpow_neg_three_halves.mul_left _)

/-- Strict positivity of `Harmonic.hurwitzDoubleSum` when $x_j \ge j + 1$, $y_r \ge r + 1$,
$a \ge 1$, and $b \ge 2$. -/
theorem hurwitzDoubleSum_pos {x y : ℕ → ℝ}
    (hx : ∀ j : ℕ, (j : ℝ) + 1 ≤ x j) (hy : ∀ r : ℕ, (r : ℝ) + 1 ≤ y r)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    0 < hurwitzDoubleSum x y a b := by
  have hx0 : 0 < x 0 := lt_of_lt_of_le (by positivity) (hx 0)
  have hy0 : 0 < y 0 := lt_of_lt_of_le (by positivity) (hy 0)
  have h00 : 0 < 1 / (x 0 ^ a * (x 0 + y 0) ^ b) := by positivity
  have hrow0 : 1 / (x 0 ^ a * (x 0 + y 0) ^ b) ≤ ∑' r : ℕ, 1 / (x 0 ^ a * (x 0 + y r) ^ b) :=
    (summable_hurwitzDoubleSum_right hx hy ha hb 0).le_tsum 0
      fun r _ ↦ one_div_pow_mul_add_pow_nonneg hx hy a b 0 r
  rw [hurwitzDoubleSum_def]
  exact lt_of_lt_of_le (lt_of_lt_of_le h00 hrow0)
    ((summable_hurwitzDoubleSum_outer hx hy ha hb).le_tsum 0
      fun j _ ↦ tsum_nonneg (one_div_pow_mul_add_pow_nonneg hx hy a b j))

/-- Product decomposition for `Harmonic.hurwitzDoubleSum`: for sequences $x_j \ge j + 1$,
$y_r \ge r + 1$ and natural numbers $a \ge 2$, $b \ge 2$,
$\bigl(\sum_{j=0}^\infty x_j^{-a}\bigr)\bigl(\sum_{r=0}^\infty y_r^{-b}\bigr) =
\sum_{d=1}^a \binom{a + b - 1 - d}{b - 1} W_{x,y}(d, a + b - d) +
\sum_{c=1}^b \binom{a + b - 1 - c}{a - 1} W_{y,x}(c, a + b - c)$. -/
theorem tsum_inv_pow_mul_tsum_inv_pow_eq {x y : ℕ → ℝ}
    (hx : ∀ j : ℕ, (j : ℝ) + 1 ≤ x j) (hy : ∀ r : ℕ, (r : ℝ) + 1 ≤ y r)
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (∑' j : ℕ, 1 / x j ^ a) * (∑' r : ℕ, 1 / y r ^ b) =
      (∑ d ∈ Icc 1 a,
          ((a + b - 1 - d).choose (b - 1) : ℝ) * hurwitzDoubleSum x y d (a + b - d)) +
        ∑ c ∈ Icc 1 b,
          ((a + b - 1 - c).choose (a - 1) : ℝ) * hurwitzDoubleSum y x c (a + b - c) := by
  have hpf : ∀ j r : ℕ, 1 / x j ^ a * (1 / y r ^ b) =
      (∑ d ∈ Icc 1 a, ((a + b - 1 - d).choose (b - 1) : ℝ) *
          (1 / (x j ^ d * (x j + y r) ^ (a + b - d)))) +
        ∑ c ∈ Icc 1 b, ((a + b - 1 - c).choose (a - 1) : ℝ) *
          (1 / (y r ^ c * (y r + x j) ^ (a + b - c))) := fun j r ↦ by
    have hxj : 0 < x j := lt_of_lt_of_le (by positivity) (hx j)
    have hyr : 0 < y r := lt_of_lt_of_le (by positivity) (hy r)
    have hxy : 0 < x j + y r := by linarith
    let u : ℝ := x j / (x j + y r)
    let v : ℝ := -(y r / (x j + y r))
    have hu : u ≠ 0 := div_ne_zero hxj.ne' hxy.ne'
    have hv : v ≠ 0 := neg_ne_zero.mpr (div_ne_zero hyr.ne' hxy.ne')
    have huv : u - v = 1 := by dsimp [u, v]; field_simp; ring
    have hid := one_div_pow_mul_pow_eq_of_sub_eq_one hu hv huv (r := a) (s := b)
      (by omega) (by omega)
    have hscale : 1 / x j ^ a * (1 / y r ^ b) =
        (-1 : ℝ) ^ b / (x j + y r) ^ (a + b) * (1 / (u ^ a * v ^ b)) := by
      have hv_pow : v ^ b = (-1 : ℝ) ^ b * (y r ^ b / (x j + y r) ^ b) := by
        dsimp [v]; rw [neg_eq_neg_one_mul, mul_pow, div_pow]
      rw [div_pow, hv_pow, pow_add]; field_simp
    rw [hscale, hid, mul_add, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun d hd ↦ ?_
      rw [mem_Icc] at hd
      have hxy_d : (x j + y r) ^ (a + b) = (x j + y r) ^ d * (x j + y r) ^ (a + b - d) := by
        rw [← pow_add]; congr 1; omega
      rw [div_pow, hxy_d]; field_simp
      rw [← pow_mul, mul_comm b 2, pow_mul]; norm_num
    · refine sum_congr rfl fun c hc ↦ ?_
      rw [mem_Icc] at hc
      have hv_c : v ^ c = (-1 : ℝ) ^ c * (y r ^ c / (y r + x j) ^ c) := by
        dsimp [v]; rw [add_comm (x j) (y r), neg_eq_neg_one_mul, mul_pow, div_pow]
      have hxy_c : (x j + y r) ^ (a + b) = (y r + x j) ^ c * (y r + x j) ^ (a + b - c) := by
        rw [add_comm (x j) (y r), ← pow_add]; congr 1; omega
      have hsgn : (-1 : ℝ) ^ b * (-1 : ℝ) ^ (b - c) = (-1 : ℝ) ^ c := by
        have h2b : b + (b - c) + c = 2 * b := by omega
        have hcc : (-1 : ℝ) ^ c * (-1 : ℝ) ^ c = 1 := by rw [← mul_pow]; norm_num
        calc (-1 : ℝ) ^ b * (-1 : ℝ) ^ (b - c)
            = (-1 : ℝ) ^ (b + (b - c) + c) * (-1 : ℝ) ^ c := by
              rw [pow_add, pow_add, mul_assoc _ ((-1 : ℝ) ^ c), hcc, mul_one]
          _ = (-1 : ℝ) ^ c := by rw [h2b, pow_mul]; norm_num
      rw [hv_c, hxy_c]; field_simp
      linear_combination ((a + b - 1 - c).choose (a - 1) : ℝ) * hsgn
  have hinner : ∀ j : ℕ, (1 / x j ^ a) * (∑' r : ℕ, 1 / y r ^ b) =
      (∑ d ∈ Icc 1 a, ((a + b - 1 - d).choose (b - 1) : ℝ) *
          ∑' r : ℕ, 1 / (x j ^ d * (x j + y r) ^ (a + b - d))) +
        ∑ c ∈ Icc 1 b, ((a + b - 1 - c).choose (a - 1) : ℝ) *
          ∑' r : ℕ, 1 / (y r ^ c * (y r + x j) ^ (a + b - c)) := fun j ↦ by
    rw [← tsum_mul_left]; simp_rw [hpf j]
    have hd_sum : ∀ d ∈ Icc 1 a, Summable (fun r : ℕ ↦ ((a + b - 1 - d).choose (b - 1) : ℝ) *
        (1 / (x j ^ d * (x j + y r) ^ (a + b - d)))) := fun d hd ↦
      (summable_hurwitzDoubleSum_right hx hy (mem_Icc.mp hd).1
        (by have := mem_Icc.mp hd; omega) j).mul_left _
    have hc_sum : ∀ c ∈ Icc 1 b, Summable (fun r : ℕ ↦ ((a + b - 1 - c).choose (a - 1) : ℝ) *
        (1 / (y r ^ c * (y r + x j) ^ (a + b - c)))) := fun c hc ↦
      (summable_hurwitzDoubleSum_left hy hx (mem_Icc.mp hc).1
        (by have := mem_Icc.mp hc; omega) j).mul_left _
    rw [((hasSum_sum fun d hd ↦ (hd_sum d hd).hasSum).add
      (hasSum_sum fun c hc ↦ (hc_sum c hc).hasSum)).tsum_eq]
    congr 1 <;> refine sum_congr rfl fun k _ ↦ tsum_mul_left
  rw [← tsum_mul_right]; simp_rw [hinner]
  have hd_outer : ∀ d ∈ Icc 1 a, Summable (fun j : ℕ ↦ ((a + b - 1 - d).choose (b - 1) : ℝ) *
      ∑' r : ℕ, 1 / (x j ^ d * (x j + y r) ^ (a + b - d))) := fun d hd ↦
    (summable_hurwitzDoubleSum_outer hx hy (mem_Icc.mp hd).1
      (by have := mem_Icc.mp hd; omega)).mul_left _
  have hc_outer : ∀ c ∈ Icc 1 b, Summable (fun j : ℕ ↦ ((a + b - 1 - c).choose (a - 1) : ℝ) *
      ∑' r : ℕ, 1 / (y r ^ c * (y r + x j) ^ (a + b - c))) := fun c hc ↦
    (summable_tsum_fst_of_nonneg
      (one_div_pow_mul_add_pow_nonneg hy hx c (a + b - c))
      (summable_hurwitzDoubleSum_right hy hx (mem_Icc.mp hc).1 (by have := mem_Icc.mp hc; omega))
      (summable_hurwitzDoubleSum_outer hy hx (mem_Icc.mp hc).1
        (by have := mem_Icc.mp hc; omega))).mul_left _
  rw [((hasSum_sum fun d hd ↦ (hd_outer d hd).hasSum).add
    (hasSum_sum fun c hc ↦ (hc_outer c hc).hasSum)).tsum_eq]
  congr 1
  · refine sum_congr rfl fun d _ ↦ by rw [tsum_mul_left]; rfl
  · refine sum_congr rfl fun c hc ↦ ?_
    rw [mem_Icc] at hc
    rw [tsum_mul_left, ← tsum_comm_of_nonneg
      (one_div_pow_mul_add_pow_nonneg hy hx c (a + b - c))
      (summable_hurwitzDoubleSum_right hy hx hc.1 (by omega))
      (summable_hurwitzDoubleSum_outer hy hx hc.1 (by omega))]
    rfl

/-- Binomial partial-fraction expansion of `Harmonic.hurwitzDoubleSum`: for sequences
$x_j \ge j + 1$, $y_r \ge r + 1$, natural numbers $a \ge 1$, $b \ge 2$, and telescoping inner sums
$g(r) = \sum_{j=0}^\infty \bigl(x_j^{-1} - (x_j + y_r)^{-1}\bigr)$ such that
$\sum_{r=0}^\infty g(r)\,y_r^{-(a+b-1)}$ is summable,
$W_{x,y}(a, b) = (-1)^{a-1}\binom{a + b - 2}{b - 1}\sum_{r=0}^\infty \frac{g(r)}{y_r^{a+b-1}} +
\sum_{c=2}^a (-1)^{a-c}\binom{a + b - 1 - c}{b - 1}
\bigl(\sum_{j=0}^\infty x_j^{-c}\bigr)\bigl(\sum_{r=0}^\infty y_r^{-(a+b-c)}\bigr) +
(-1)^a \sum_{d=2}^b \binom{a + b - 1 - d}{a - 1} W_{y,x}(a + b - d, d)$. -/
theorem hurwitzDoubleSum_eq_head_add_sum {x y g : ℕ → ℝ}
    (hx : ∀ j : ℕ, (j : ℝ) + 1 ≤ x j) (hy : ∀ r : ℕ, (r : ℝ) + 1 ≤ y r)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hg_j : ∀ r : ℕ, HasSum (fun j : ℕ ↦ 1 / x j - 1 / (x j + y r)) (g r))
    (hg_r : Summable (fun r : ℕ ↦ g r / y r ^ (a + b - 1))) :
    hurwitzDoubleSum x y a b =
      (-1 : ℝ) ^ (a - 1) * ((a + b - 2).choose (b - 1) : ℝ) *
          (∑' r : ℕ, g r / y r ^ (a + b - 1)) +
        (∑ c ∈ Icc 2 a, (-1 : ℝ) ^ (a - c) * ((a + b - 1 - c).choose (b - 1) : ℝ) *
          (∑' j : ℕ, 1 / x j ^ c) * (∑' r : ℕ, 1 / y r ^ (a + b - c))) +
        (-1 : ℝ) ^ a * ∑ d ∈ Icc 2 b,
          ((a + b - 1 - d).choose (a - 1) : ℝ) * hurwitzDoubleSum y x (a + b - d) d := by
  rw [hurwitzDoubleSum_def, tsum_comm_of_nonneg (one_div_pow_mul_add_pow_nonneg hx hy a b)
    (summable_hurwitzDoubleSum_right hx hy ha hb)
    (summable_hurwitzDoubleSum_outer hx hy ha hb)]
  have hpf : ∀ r j : ℕ, 1 / (x j ^ a * (x j + y r) ^ b) =
      (-1 : ℝ) ^ (a - 1) * ((a + b - 2).choose (b - 1) : ℝ) / y r ^ (a + b - 1) *
          (1 / x j - 1 / (x j + y r)) +
        (∑ c ∈ Icc 2 a, (-1 : ℝ) ^ (a - c) * ((a + b - 1 - c).choose (b - 1) : ℝ) *
          (1 / y r ^ (a + b - c)) * (1 / x j ^ c)) +
        ∑ d ∈ Icc 2 b, (-1 : ℝ) ^ a * ((a + b - 1 - d).choose (a - 1) : ℝ) *
          (1 / (y r ^ (a + b - d) * (y r + x j) ^ d)) := fun r j ↦ by
    have hxj : 0 < x j := lt_of_lt_of_le (by positivity) (hx j)
    have hyr : 0 < y r := lt_of_lt_of_le (by positivity) (hy r)
    have hxy : 0 < x j + y r := by linarith
    let u : ℝ := (x j + y r) / y r
    let v : ℝ := x j / y r
    have hu : u ≠ 0 := div_ne_zero hxy.ne' hyr.ne'
    have hv : v ≠ 0 := div_ne_zero hxj.ne' hyr.ne'
    have huv : u - v = 1 := by dsimp [u, v]; field_simp; ring
    have hid := one_div_pow_mul_pow_eq_of_sub_eq_one hu hv huv (r := b) (s := a) (by omega) ha
    have hscale : 1 / (x j ^ a * (x j + y r) ^ b) =
        1 / y r ^ (a + b) * (1 / (u ^ b * v ^ a)) := by
      rw [div_pow, div_pow, pow_add]; field_simp
    have hIb : Icc 1 b = insert 1 (Icc 2 b) := by ext d; simp only [mem_Icc, mem_insert]; omega
    have hIa : Icc 1 a = insert 1 (Icc 2 a) := by ext c; simp only [mem_Icc, mem_insert]; omega
    rw [hscale, hid, mul_add, mul_sum, mul_sum, hIb, sum_insert (by simp), hIa,
      sum_insert (by simp)]
    have hba1 : b + a - 1 - 1 = a + b - 2 := by omega
    have hy_pow : y r ^ (a + b) = y r * y r ^ (a + b - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hd1 : 1 / y r ^ (a + b) *
        ((-1 : ℝ) ^ a * ((b + a - 1 - 1).choose (a - 1) : ℝ) / u ^ 1) =
        -((-1 : ℝ) ^ (a - 1) * ((a + b - 2).choose (b - 1) : ℝ) / y r ^ (a + b - 1) *
          (1 / (x j + y r))) := by
      have hsub : a + b - 2 - (a - 1) = b - 1 := by omega
      have hch : (a + b - 2).choose (a - 1) = (a + b - 2).choose (b - 1) := by
        rw [← hsub, Nat.choose_symm (by omega)]
      have hsign : (-1 : ℝ) ^ a = -((-1 : ℝ) ^ (a - 1)) := by
        conv_lhs => rw [Nat.eq_add_of_sub_eq ha rfl, pow_succ]
        ring
      dsimp [u]; rw [pow_one, hba1, hch, hsign, hy_pow]; field_simp
    have hc1 : 1 / y r ^ (a + b) *
        ((-1 : ℝ) ^ (a - 1) * ((b + a - 1 - 1).choose (b - 1) : ℝ) / v ^ 1) =
        (-1 : ℝ) ^ (a - 1) * ((a + b - 2).choose (b - 1) : ℝ) / y r ^ (a + b - 1) *
          (1 / x j) := by dsimp [v]; rw [pow_one, hba1, hy_pow]; field_simp
    have hd_rest : (∑ d ∈ Icc 2 b, 1 / y r ^ (a + b) *
        ((-1 : ℝ) ^ a * ((b + a - 1 - d).choose (a - 1) : ℝ) / u ^ d)) =
        ∑ d ∈ Icc 2 b, (-1 : ℝ) ^ a * ((a + b - 1 - d).choose (a - 1) : ℝ) *
          (1 / (y r ^ (a + b - d) * (y r + x j) ^ d)) := by
      refine sum_congr rfl fun d hd ↦ ?_
      rw [mem_Icc] at hd
      have hba : b + a - 1 - d = a + b - 1 - d := by omega
      have hu_d : u ^ d = (y r + x j) ^ d / y r ^ d := by
        dsimp [u]; rw [add_comm (x j) (y r), div_pow]
      have hy_d : y r ^ (a + b) = y r ^ d * y r ^ (a + b - d) := by
        rw [← pow_add]; congr 1; omega
      rw [hba, hu_d, hy_d]; field_simp
    have hc_rest : (∑ c ∈ Icc 2 a, 1 / y r ^ (a + b) *
        ((-1 : ℝ) ^ (a - c) * ((b + a - 1 - c).choose (b - 1) : ℝ) / v ^ c)) =
        ∑ c ∈ Icc 2 a, (-1 : ℝ) ^ (a - c) * ((a + b - 1 - c).choose (b - 1) : ℝ) *
          (1 / y r ^ (a + b - c)) * (1 / x j ^ c) := by
      refine sum_congr rfl fun c hc ↦ ?_
      rw [mem_Icc] at hc
      have hba : b + a - 1 - c = a + b - 1 - c := by omega
      have hy_c : y r ^ (a + b) = y r ^ c * y r ^ (a + b - c) := by
        rw [← pow_add]; congr 1; omega
      rw [hba, div_pow, hy_c]; field_simp
    rw [hd1, hc1, hd_rest, hc_rest]; ring
  have hinner : ∀ r : ℕ, (∑' j : ℕ, 1 / (x j ^ a * (x j + y r) ^ b)) =
      (-1 : ℝ) ^ (a - 1) * ((a + b - 2).choose (b - 1) : ℝ) * (g r / y r ^ (a + b - 1)) +
        (∑ c ∈ Icc 2 a, (-1 : ℝ) ^ (a - c) * ((a + b - 1 - c).choose (b - 1) : ℝ) *
          (∑' j : ℕ, 1 / x j ^ c) * (1 / y r ^ (a + b - c))) +
        ∑ d ∈ Icc 2 b, (-1 : ℝ) ^ a * ((a + b - 1 - d).choose (a - 1) : ℝ) *
          ∑' j : ℕ, 1 / (y r ^ (a + b - d) * (y r + x j) ^ d) := fun r ↦ by
    simp_rw [hpf r]
    have hhead_j := (hg_j r).mul_left
      ((-1 : ℝ) ^ (a - 1) * ((a + b - 2).choose (b - 1) : ℝ) / y r ^ (a + b - 1))
    have hc_j : ∀ c ∈ Icc 2 a, HasSum (fun j : ℕ ↦
        (-1 : ℝ) ^ (a - c) * ((a + b - 1 - c).choose (b - 1) : ℝ) *
          (1 / y r ^ (a + b - c)) * (1 / x j ^ c))
        ((-1 : ℝ) ^ (a - c) * ((a + b - 1 - c).choose (b - 1) : ℝ) *
          (∑' j : ℕ, 1 / x j ^ c) * (1 / y r ^ (a + b - c))) := fun c hc ↦ by
      rw [mem_Icc] at hc
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((summable_inv_pow_of_nat_add_one_le hx hc.1).hasSum).mul_left
          ((-1 : ℝ) ^ (a - c) * ((a + b - 1 - c).choose (b - 1) : ℝ) * (1 / y r ^ (a + b - c)))
    have hd_j : ∀ d ∈ Icc 2 b, HasSum (fun j : ℕ ↦
        (-1 : ℝ) ^ a * ((a + b - 1 - d).choose (a - 1) : ℝ) *
          (1 / (y r ^ (a + b - d) * (y r + x j) ^ d))) _ := fun d hd ↦ by
      rw [mem_Icc] at hd
      exact ((summable_hurwitzDoubleSum_right hy hx (by omega) hd.1 r).hasSum).mul_left _
    rw [((hhead_j.add (hasSum_sum hc_j)).add (hasSum_sum hd_j)).tsum_eq]; ring
  simp_rw [hinner]
  have hhead_r := hg_r.hasSum.mul_left ((-1 : ℝ) ^ (a - 1) * ((a + b - 2).choose (b - 1) : ℝ))
  have hc_r : ∀ c ∈ Icc 2 a, HasSum (fun r : ℕ ↦
      (-1 : ℝ) ^ (a - c) * ((a + b - 1 - c).choose (b - 1) : ℝ) *
        (∑' j : ℕ, 1 / x j ^ c) * (1 / y r ^ (a + b - c))) _ := fun c hc ↦ by
    rw [mem_Icc] at hc
    exact ((summable_inv_pow_of_nat_add_one_le hy (by omega)).hasSum).mul_left _
  have hd_r : ∀ d ∈ Icc 2 b, HasSum (fun r : ℕ ↦
      (-1 : ℝ) ^ a * ((a + b - 1 - d).choose (a - 1) : ℝ) *
        ∑' j : ℕ, 1 / (y r ^ (a + b - d) * (y r + x j) ^ d)) _ := fun d hd ↦ by
    rw [mem_Icc] at hd
    exact ((summable_hurwitzDoubleSum_outer hy hx (by omega) hd.1).hasSum).mul_left _
  rw [((hhead_r.add (hasSum_sum hc_r)).add (hasSum_sum hd_r)).tsum_eq, mul_sum]
  congr 1; refine sum_congr rfl fun d _ ↦ by rw [hurwitzDoubleSum_def]; ring

end Harmonic
