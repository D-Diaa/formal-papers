module

public import PaperLib.NumericalAnalysis.Approximation.ApproxTaylorPoly
public import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Taylor-Expanded Composite Midpoint Quadrature

Higher-order numerical quadrature built on `PaperLib.Quadrature.compositeMidpointSum` and
`PaperLib.Approximation.approxTaylorPoly` over $[a, b]$ and $[0, 1]$:

1. **Midpoint nodes and Taylor-expanded midpoint rules**: `midpointNode`, `taylorMidpoint`, and
   `evenTaylorMidpoint`, with parity collapse (`taylorMidpoint_eq_evenTaylorMidpoint`), linearity,
   symmetric panel-integral identities, and unit-interval double-sum expansions.
2. **Continuous convergence**: `compositeMidpointSum_tendsto_integral` for
   `ContinuousOn f (Icc a b)`.
3. **Quantitative error bounds**: $O(L^{-(2K + 2)})$ error bounds for `evenTaylorMidpoint` and
   `taylorMidpoint` under `ContDiffOn ℝ (2 * K + 2 : ℕ)` with sharp factorial-power constants.
4. **Sharp convergence for arbitrary order $M$**: convergence as $L \to \infty$ under continuity on
   $[a, b]$ and uniform boundedness of $f^{(2k)}$ ($1 \le k \le \lfloor M/2 \rfloor$) on $(a, b)$,
   plus $M \le 1$, $C^M$, and $C^\infty$ corollaries.
5. **Exactness and sharpness**: monomial exactness up to degree $2K + 1$, exact closed-form error
   for $x^{2K + 2}$ on $[a, b]$, and unit-interval single-panel constant saturation.

## Main declarations

- `Quadrature.midpointNode`, `Quadrature.midpointNode_mem_Icc`, `Quadrature.midpointNode_mem_Ioo`,
  `Quadrature.midpointNode_unit`, `Quadrature.compositeMidpointSum_eq_sum_midpointNode`.
- `Quadrature.taylorMidpoint`, `Quadrature.evenTaylorMidpoint`,
  `Quadrature.taylorMidpoint_eq_evenTaylorMidpoint`, `Quadrature.taylorMidpoint_unit`,
  `Quadrature.evenTaylorMidpoint_unit`, `Quadrature.integral_sub_pow_symm`,
  `Quadrature.integral_approxTaylorPoly_symm`,
  `Quadrature.taylorMidpoint_eq_sum_integral_approxTaylorPoly`.
- `Quadrature.compositeMidpointSum_tendsto_integral`.
- `Quadrature.abs_integral_sub_evenTaylorMidpoint_le`,
  `Quadrature.abs_integral_sub_taylorMidpoint_le`,
  `Quadrature.abs_integral_unit_sub_evenTaylorMidpoint_le`.
- `Quadrature.evenTaylorMidpoint_tendsto_integral`,
  `Quadrature.taylorMidpoint_tendsto_integral_of_le_one`,
  `Quadrature.taylorMidpoint_tendsto_integral`,
  `Quadrature.taylorMidpoint_tendsto_integral_of_contDiffOn`,
  `Quadrature.taylorMidpoint_tendsto_integral_of_contDiff_infty`.
- `Quadrature.evenTaylorMidpoint_pow`, `Quadrature.taylorMidpoint_pow`,
  `Quadrature.integral_pow_sub_evenTaylorMidpoint_pow`,
  `Quadrature.integral_unit_pow_sub_evenTaylorMidpoint_one`.
-/

@[expose] public section

noncomputable section

namespace Quadrature

open scoped BigOperators Nat ContDiff
open MeasureTheory Set Filter
open PaperLib.Quadrature
  (compositeMidpointSum compositeMidpointSum_def compositeMidpointSum_zero
    compositeMidpointSum_smul compositeMidpointSum_const compositeMidpointSum_zero_steps)
open PaperLib.Approximation
  (approxTaylorPoly approxTaylorPoly_def approxTaylorPoly_at_center
    approxTaylorPoly_eq_taylorWithinEval continuous_approxTaylorPoly)

/-! ### Midpoint Nodes and Taylor-Expanded Midpoint Rules -/

/-- The $j$-th midpoint node of the uniform $L$-panel subdivision of $[a, b]$:
$a + (j + 1/2)(b - a)/L$. -/
def midpointNode (a b : ℝ) (L j : ℕ) : ℝ :=
  a + ((j : ℝ) + 1 / 2) * ((b - a) / L)

theorem midpointNode_def (a b : ℝ) (L j : ℕ) :
    midpointNode a b L j = a + ((j : ℝ) + 1 / 2) * ((b - a) / L) := rfl

@[simp] theorem midpointNode_self (a : ℝ) (L j : ℕ) :
    midpointNode a a L j = a := by simp [midpointNode_def]

@[simp] theorem midpointNode_zero_steps (a b : ℝ) (j : ℕ) :
    midpointNode a b 0 j = a := by simp [midpointNode_def]

/-- For $a < b$ and $j < L$, the $j$-th midpoint node lies strictly inside $(a, b)$. -/
theorem midpointNode_mem_Ioo {a b : ℝ} {L j : ℕ} (hab : a < b) (hj : j < L) :
    midpointNode a b L j ∈ Ioo a b := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hh : 0 < (b - a) / L := div_pos (sub_pos.mpr hab) hL
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 / 2 := by positivity
  have hj1 : (j : ℝ) + 1 / 2 < L := by linarith [show (j : ℝ) + 1 ≤ L by exact_mod_cast hj]
  rw [midpointNode_def]
  have hmul := mul_lt_mul_of_pos_right hj1 hh
  rw [mul_div_cancel₀ _ hL.ne'] at hmul
  exact ⟨by nlinarith, by linarith⟩

/-- For $a \le b$ and $j < L$, the $j$-th midpoint node lies in $[a, b]$. -/
theorem midpointNode_mem_Icc {a b : ℝ} {L j : ℕ} (hab : a ≤ b) (hj : j < L) :
    midpointNode a b L j ∈ Icc a b :=
  (eq_or_lt_of_le hab).elim (fun h ↦ by subst h; simp)
    (fun h ↦ Ioo_subset_Icc_self (midpointNode_mem_Ioo h hj))

/-- On $[0, 1]$, the $j$-th $L$-panel midpoint node equals $(2j + 1)/(2L)$. -/
theorem midpointNode_unit (L j : ℕ) :
    midpointNode 0 1 L j = (2 * (j : ℝ) + 1) / (2 * (L : ℝ)) := by
  rw [midpointNode_def]
  rcases eq_or_ne (L : ℝ) 0 with hL | hL
  · simp [hL]
  · field_simp [hL]; ring

/-- Rewriting `compositeMidpointSum` in terms of `midpointNode`. -/
theorem compositeMidpointSum_eq_sum_midpointNode (f : ℝ → ℝ) (a b : ℝ) (L : ℕ) :
    compositeMidpointSum f a b L =
      ((b - a) / L) * ∑ j ∈ Finset.range L, f (midpointNode a b L j) := by
  simp only [compositeMidpointSum_def, midpointNode_def]

private lemma midpointNode_reflect (a b : ℝ) {L j : ℕ} (hj : j < L) :
    midpointNode b a L (L - 1 - j) = midpointNode a b L j := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hj).ne'
  rw [midpointNode_def, midpointNode_def,
    show ((L - 1 - j : ℕ) : ℝ) = (L : ℝ) - 1 - (j : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]]
  field_simp [hL0]; ring

/-- The order-$M$, $L$-panel Taylor-expanded composite midpoint quadrature of $f$ on $[a, b]$:
$\sum_{n = 0}^M \frac{1 + (-1)^n}{(n + 1)!\, 2^{n + 1}} \left(\frac{b - a}{L}\right)^{n + 1}
\sum_{j = 0}^{L - 1} f^{(n)}(x_{L, j})$. -/
def taylorMidpoint (f : ℝ → ℝ) (a b : ℝ) (L M : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (M + 1),
    ((1 + (-1 : ℝ) ^ n) / (((n + 1)! : ℝ) * (2 : ℝ) ^ (n + 1))) *
      ((b - a) / L) ^ (n + 1) *
      ∑ j ∈ Finset.range L, iteratedDeriv n f (midpointNode a b L j)

/-- The even-indexed Taylor-expanded composite midpoint quadrature of order $2K$ with $L$ panels
on $[a, b]$:
$\sum_{k = 0}^K \frac{((b - a)/(2L))^{2k}}{(2k + 1)!}\, M_L(f^{(2k)}; a, b)$. -/
def evenTaylorMidpoint (f : ℝ → ℝ) (a b : ℝ) (L K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1),
    ((b - a) / (2 * L)) ^ (2 * k) / ((2 * k + 1)! : ℝ) *
      compositeMidpointSum (iteratedDeriv (2 * k) f) a b L

theorem taylorMidpoint_def (f : ℝ → ℝ) (a b : ℝ) (L M : ℕ) :
    taylorMidpoint f a b L M =
      ∑ n ∈ Finset.range (M + 1),
        ((1 + (-1 : ℝ) ^ n) / (((n + 1)! : ℝ) * (2 : ℝ) ^ (n + 1))) *
          ((b - a) / L) ^ (n + 1) *
          ∑ j ∈ Finset.range L, iteratedDeriv n f (midpointNode a b L j) := rfl

theorem evenTaylorMidpoint_def (f : ℝ → ℝ) (a b : ℝ) (L K : ℕ) :
    evenTaylorMidpoint f a b L K =
      ∑ k ∈ Finset.range (K + 1),
        ((b - a) / (2 * L)) ^ (2 * k) / ((2 * k + 1)! : ℝ) *
          compositeMidpointSum (iteratedDeriv (2 * k) f) a b L := rfl

private lemma sum_range_eq_sum_even {g : ℕ → ℝ} (hodd : ∀ k, g (2 * k + 1) = 0) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), g n = ∑ k ∈ Finset.range (M / 2 + 1), g (2 * k) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k) / 2 = k by omega, show (k + k + 1) / 2 = k by omega,
        show k + k + 1 = 2 * k + 1 by omega, hodd k, add_zero]
    · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        Finset.sum_range_succ (fun i ↦ g (2 * i)) (k + 1)]

/-- Parity collapse: odd-order Taylor terms cancel identically, so `taylorMidpoint f a b L M`
equals `evenTaylorMidpoint f a b L (M / 2)` for all `f`, `a`, `b`, `L`, and `M`. -/
theorem taylorMidpoint_eq_evenTaylorMidpoint (f : ℝ → ℝ) (a b : ℝ) (L M : ℕ) :
    taylorMidpoint f a b L M = evenTaylorMidpoint f a b L (M / 2) := by
  rw [taylorMidpoint_def, evenTaylorMidpoint_def,
    sum_range_eq_sum_even (fun k ↦ by simp [pow_add, pow_mul])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [compositeMidpointSum_eq_sum_midpointNode,
    show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num,
    show ((b - a) / (2 * (L : ℝ))) ^ (2 * k) = ((b - a) / (L : ℝ)) ^ (2 * k) / (2 : ℝ) ^ (2 * k) by
      rw [show (b - a) / (2 * (L : ℝ)) = ((b - a) / (L : ℝ)) / 2 by ring, div_pow],
    pow_succ ((b - a) / L) (2 * k), pow_succ (2 : ℝ) (2 * k)]
  ring

@[simp] theorem evenTaylorMidpoint_zero_order (f : ℝ → ℝ) (a b : ℝ) (L : ℕ) :
    evenTaylorMidpoint f a b L 0 = compositeMidpointSum f a b L := by simp [evenTaylorMidpoint_def]

@[simp] theorem taylorMidpoint_zero_order (f : ℝ → ℝ) (a b : ℝ) (L : ℕ) :
    taylorMidpoint f a b L 0 = compositeMidpointSum f a b L := by
  simp [taylorMidpoint_eq_evenTaylorMidpoint]

@[simp] theorem taylorMidpoint_one_order (f : ℝ → ℝ) (a b : ℝ) (L : ℕ) :
    taylorMidpoint f a b L 1 = compositeMidpointSum f a b L := by
  simp [taylorMidpoint_eq_evenTaylorMidpoint]

@[simp] theorem evenTaylorMidpoint_zero_steps (f : ℝ → ℝ) (a b : ℝ) (K : ℕ) :
    evenTaylorMidpoint f a b 0 K = 0 := by simp [evenTaylorMidpoint_def]

@[simp] theorem taylorMidpoint_zero_steps (f : ℝ → ℝ) (a b : ℝ) (M : ℕ) :
    taylorMidpoint f a b 0 M = 0 := by simp [taylorMidpoint_eq_evenTaylorMidpoint]

@[simp] theorem evenTaylorMidpoint_self (f : ℝ → ℝ) (a : ℝ) (L K : ℕ) :
    evenTaylorMidpoint f a a L K = 0 := by simp [evenTaylorMidpoint_def]

@[simp] theorem taylorMidpoint_self (f : ℝ → ℝ) (a : ℝ) (L M : ℕ) :
    taylorMidpoint f a a L M = 0 := by simp [taylorMidpoint_eq_evenTaylorMidpoint]

@[simp] theorem evenTaylorMidpoint_zero (a b : ℝ) (L K : ℕ) :
    evenTaylorMidpoint (fun _ ↦ 0) a b L K = 0 := by
  rw [evenTaylorMidpoint_def]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [show iteratedDeriv (2 * k) (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from
      funext fun _ ↦ iteratedDeriv_const_zero, compositeMidpointSum_zero, mul_zero]

@[simp] theorem taylorMidpoint_zero (a b : ℝ) (L M : ℕ) :
    taylorMidpoint (fun _ ↦ 0) a b L M = 0 := by simp [taylorMidpoint_eq_evenTaylorMidpoint]

/-- Scalar homogeneity of `evenTaylorMidpoint`. -/
theorem evenTaylorMidpoint_smul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) (L K : ℕ) :
    evenTaylorMidpoint (fun x ↦ c * f x) a b L K = c * evenTaylorMidpoint f a b L K := by
  rw [evenTaylorMidpoint_def, evenTaylorMidpoint_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show iteratedDeriv (2 * k) (fun x ↦ c * f x) = fun x ↦ c * iteratedDeriv (2 * k) f x from
    funext fun x ↦ iteratedDeriv_const_mul_field (x := x) c f, compositeMidpointSum_smul]; ring

/-- Scalar homogeneity of `taylorMidpoint`. -/
theorem taylorMidpoint_smul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) (L M : ℕ) :
    taylorMidpoint (fun x ↦ c * f x) a b L M = c * taylorMidpoint f a b L M := by
  simp only [taylorMidpoint_eq_evenTaylorMidpoint, evenTaylorMidpoint_smul]

@[simp] theorem evenTaylorMidpoint_neg (f : ℝ → ℝ) (a b : ℝ) (L K : ℕ) :
    evenTaylorMidpoint (fun x ↦ -f x) a b L K = -evenTaylorMidpoint f a b L K := by
  simpa using evenTaylorMidpoint_smul (-1) f a b L K

@[simp] theorem taylorMidpoint_neg (f : ℝ → ℝ) (a b : ℝ) (L M : ℕ) :
    taylorMidpoint (fun x ↦ -f x) a b L M = -taylorMidpoint f a b L M := by
  simp only [taylorMidpoint_eq_evenTaylorMidpoint, evenTaylorMidpoint_neg]

/-- Additivity of `evenTaylorMidpoint` when both integrands are $C^{2K}$ at all midpoint nodes. -/
theorem evenTaylorMidpoint_add {f g : ℝ → ℝ} {a b : ℝ} {L K : ℕ}
    (hf : ∀ j < L, ContDiffAt ℝ (2 * K : ℕ) f (midpointNode a b L j))
    (hg : ∀ j < L, ContDiffAt ℝ (2 * K : ℕ) g (midpointNode a b L j)) :
    evenTaylorMidpoint (fun x ↦ f x + g x) a b L K =
      evenTaylorMidpoint f a b L K + evenTaylorMidpoint g a b L K := by
  rw [evenTaylorMidpoint_def, evenTaylorMidpoint_def, evenTaylorMidpoint_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : 2 * k ≤ 2 * K := by have := Finset.mem_range.mp hk; omega
  rw [show compositeMidpointSum (iteratedDeriv (2 * k) (fun x ↦ f x + g x)) a b L =
      compositeMidpointSum (iteratedDeriv (2 * k) f) a b L +
        compositeMidpointSum (iteratedDeriv (2 * k) g) a b L by
    simp only [compositeMidpointSum_eq_sum_midpointNode]
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun j hj ↦
      iteratedDeriv_fun_add ((hf j (Finset.mem_range.mp hj)).of_le (by exact_mod_cast hk_le))
        ((hg j (Finset.mem_range.mp hj)).of_le (by exact_mod_cast hk_le))), mul_add]

/-- Additivity of `taylorMidpoint` when both integrands are $C^M$ at all midpoint nodes. -/
theorem taylorMidpoint_add {f g : ℝ → ℝ} {a b : ℝ} {L M : ℕ}
    (hf : ∀ j < L, ContDiffAt ℝ M f (midpointNode a b L j))
    (hg : ∀ j < L, ContDiffAt ℝ M g (midpointNode a b L j)) :
    taylorMidpoint (fun x ↦ f x + g x) a b L M =
      taylorMidpoint f a b L M + taylorMidpoint g a b L M := by
  have hle : 2 * (M / 2) ≤ M := by omega
  simp only [taylorMidpoint_eq_evenTaylorMidpoint]
  exact evenTaylorMidpoint_add (fun j hj ↦ (hf j hj).of_le (by exact_mod_cast hle))
    (fun j hj ↦ (hg j hj).of_le (by exact_mod_cast hle))

/-- Exact integration of constants by `evenTaylorMidpoint` for $L \ge 1$. -/
theorem evenTaylorMidpoint_const (c a b : ℝ) {L : ℕ} (hL : 1 ≤ L) (K : ℕ) :
    evenTaylorMidpoint (fun _ ↦ c) a b L K = (b - a) * c := by
  rw [evenTaylorMidpoint_def, Finset.sum_eq_single 0]
  · simp [compositeMidpointSum_const c a b hL]
  · intro k _ hk0
    rw [show iteratedDeriv (2 * k) (fun _ : ℝ ↦ c) = fun _ ↦ 0 from
      funext fun _ ↦ by simp [iteratedDeriv_const, show 2 * k ≠ 0 by omega],
      compositeMidpointSum_zero, mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ K)) h0

/-- Exact integration of constants by `taylorMidpoint` for $L \ge 1$. -/
theorem taylorMidpoint_const (c a b : ℝ) {L : ℕ} (hL : 1 ≤ L) (M : ℕ) :
    taylorMidpoint (fun _ ↦ c) a b L M = (b - a) * c := by
  rw [taylorMidpoint_eq_evenTaylorMidpoint, evenTaylorMidpoint_const c a b hL]

/-- Orientation reversal of `evenTaylorMidpoint`: swapping $[a, b]$ to $[b, a]$ negates the rule. -/
theorem evenTaylorMidpoint_swap (f : ℝ → ℝ) (a b : ℝ) (L K : ℕ) :
    evenTaylorMidpoint f b a L K = -evenTaylorMidpoint f a b L K := by
  rw [evenTaylorMidpoint_def, evenTaylorMidpoint_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show ((a - b) / (2 * (L : ℝ))) ^ (2 * k) = ((b - a) / (2 * (L : ℝ))) ^ (2 * k) by
    rw [show (a - b) / (2 * (L : ℝ)) = -((b - a) / (2 * (L : ℝ))) by ring,
      Even.neg_pow (even_two_mul k)]]
  have hcm : compositeMidpointSum (iteratedDeriv (2 * k) f) b a L =
      -compositeMidpointSum (iteratedDeriv (2 * k) f) a b L := by
    simp only [compositeMidpointSum_eq_sum_midpointNode]
    rw [← Finset.sum_range_reflect (fun j ↦ iteratedDeriv (2 * k) f (midpointNode b a L j)) L,
      show ∑ j ∈ Finset.range L, iteratedDeriv (2 * k) f (midpointNode b a L (L - 1 - j)) =
          ∑ j ∈ Finset.range L, iteratedDeriv (2 * k) f (midpointNode a b L j) from
        Finset.sum_congr rfl fun j hj ↦
          congrArg _ (midpointNode_reflect a b (Finset.mem_range.mp hj))]
    ring
  rw [hcm, mul_neg]

/-- Orientation reversal of `taylorMidpoint`: swapping $[a, b]$ to $[b, a]$ negates the rule. -/
theorem taylorMidpoint_swap (f : ℝ → ℝ) (a b : ℝ) (L M : ℕ) :
    taylorMidpoint f b a L M = -taylorMidpoint f a b L M := by
  rw [taylorMidpoint_eq_evenTaylorMidpoint, taylorMidpoint_eq_evenTaylorMidpoint,
    evenTaylorMidpoint_swap]

/-! ### Unit-Interval and Symmetric Panel-Integral Identities -/

/-- Unit-interval double-sum expansion of `taylorMidpoint f 0 1 L M`:
$\sum_{j = 0}^{L - 1} \sum_{n = 0}^M \frac{1 + (-1)^n}{(2L)^{n + 1}(n + 1)!}
f^{(n)}\!\left(\frac{2j + 1}{2L}\right)$. -/
theorem taylorMidpoint_unit (f : ℝ → ℝ) (L M : ℕ) :
    taylorMidpoint f 0 1 L M =
      ∑ j ∈ Finset.range L, ∑ n ∈ Finset.range (M + 1),
        ((1 + (-1 : ℝ) ^ n) / ((2 * (L : ℝ)) ^ (n + 1) * ((n + 1)! : ℝ))) *
          iteratedDeriv n f ((2 * (j : ℝ) + 1) / (2 * (L : ℝ))) := by
  rw [taylorMidpoint_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [midpointNode_unit, sub_zero, one_div, inv_pow, mul_pow]; ring

/-- Unit-interval double-sum expansion of `evenTaylorMidpoint f 0 1 L K`:
$\sum_{j = 0}^{L - 1} \sum_{k = 0}^K \frac{2}{(2L)^{2k + 1}(2k + 1)!}
f^{(2k)}\!\left(\frac{2j + 1}{2L}\right)$. -/
theorem evenTaylorMidpoint_unit (f : ℝ → ℝ) (L K : ℕ) :
    evenTaylorMidpoint f 0 1 L K =
      ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range (K + 1),
        (2 / ((2 * (L : ℝ)) ^ (2 * k + 1) * ((2 * k + 1)! : ℝ))) *
          iteratedDeriv (2 * k) f ((2 * (j : ℝ) + 1) / (2 * (L : ℝ))) := by
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · simp
  · have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
    rw [evenTaylorMidpoint_def]
    simp_rw [compositeMidpointSum_eq_sum_midpointNode, ← mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [midpointNode_unit]; congr 1
    rw [sub_zero, one_div, inv_pow, pow_succ (2 * (L : ℝ)) (2 * k)]; field_simp [hL0]

/-- Symmetric monomial panel integral:
$\int_{c - r}^{c + r} (t - c)^n\,dt = \frac{1 + (-1)^n}{n + 1} r^{n + 1}$. -/
theorem integral_sub_pow_symm (c r : ℝ) (n : ℕ) :
    ∫ t in (c - r)..(c + r), (t - c) ^ n =
      ((1 + (-1 : ℝ) ^ n) / ((n : ℝ) + 1)) * r ^ (n + 1) := by
  have hshift := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ n) c
    (a := c - r) (b := c + r)
  rw [show c - r - c = -r by ring, show c + r - c = r by ring] at hshift
  rw [hshift, integral_pow, show (-r) ^ (n + 1) = -((-1 : ℝ) ^ n * r ^ (n + 1)) by
    rw [neg_eq_neg_one_mul, mul_pow, pow_succ (-1 : ℝ) n]; ring]
  ring

/-- Exact integral of the center-$c$, degree-$M$ Taylor polynomial of $f$ over $[c - r, c + r]$. -/
theorem integral_approxTaylorPoly_symm (f : ℝ → ℝ) (c r : ℝ) (M : ℕ) :
    ∫ t in (c - r)..(c + r), approxTaylorPoly (fun n ↦ iteratedDeriv n f c) M c t =
      ∑ n ∈ Finset.range (M + 1),
        ((1 + (-1 : ℝ) ^ n) / (((n + 1)! : ℝ) * (2 : ℝ) ^ (n + 1))) *
          (2 * r) ^ (n + 1) * iteratedDeriv n f c := by
  have hdef : (fun t ↦ approxTaylorPoly (fun n ↦ iteratedDeriv n f c) M c t) =
      fun t ↦ ∑ n ∈ Finset.range (M + 1), (iteratedDeriv n f c / (n ! : ℝ)) * (t - c) ^ n :=
    funext fun t ↦ by rw [approxTaylorPoly_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdef, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_sub_pow_symm, mul_pow,
      show ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) by rw [Nat.factorial_succ]; push_cast; ring]
    field_simp [pow_ne_zero (n + 1) (two_ne_zero (α := ℝ)),
      (by positivity : (n : ℝ) + 1 ≠ 0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · intro n _
    exact (by fun_prop : Continuous fun t : ℝ ↦
      (iteratedDeriv n f c / (n ! : ℝ)) * (t - c) ^ n).intervalIntegrable _ _

/-- `taylorMidpoint f a b L M` is the sum over all $L$ panels of the exact panel integrals of the
local degree-$M$ midpoint Taylor polynomials of $f$. -/
theorem taylorMidpoint_eq_sum_integral_approxTaylorPoly (f : ℝ → ℝ) (a b : ℝ) (L M : ℕ) :
    taylorMidpoint f a b L M =
      ∑ j ∈ Finset.range L,
        ∫ t in (midpointNode a b L j - (b - a) / (2 * L))..
            (midpointNode a b L j + (b - a) / (2 * L)),
          approxTaylorPoly (fun n ↦ iteratedDeriv n f (midpointNode a b L j)) M
            (midpointNode a b L j) t := by
  rw [taylorMidpoint_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_approxTaylorPoly_symm, show 2 * ((b - a) / (2 * (L : ℝ))) = (b - a) / L by ring]

/-! ### Panel Decomposition Helpers -/

private lemma panel_left_eq (a b : ℝ) (L j : ℕ) :
    midpointNode a b L j - (b - a) / (2 * L) = a + (j : ℝ) * ((b - a) / L) := by
  rw [midpointNode_def]; ring

private lemma panel_right_eq (a b : ℝ) (L j : ℕ) :
    midpointNode a b L j + (b - a) / (2 * L) = a + ((j + 1 : ℕ) : ℝ) * ((b - a) / L) := by
  rw [midpointNode_def]; push_cast; ring

private lemma panel_bounds {a b : ℝ} {L j : ℕ} (hab : a ≤ b) (hj : j < L) :
    a ≤ midpointNode a b L j - (b - a) / (2 * L) ∧
      midpointNode a b L j - (b - a) / (2 * L) ≤ midpointNode a b L j + (b - a) / (2 * L) ∧
      midpointNode a b L j + (b - a) / (2 * L) ≤ b := by
  rw [panel_left_eq, panel_right_eq]
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hj).ne'
  have hh : 0 ≤ (b - a) / L := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg L)
  have hjL : ((j + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hj
  refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j], by push_cast; nlinarith, ?_⟩
  have hle : a + ((j + 1 : ℕ) : ℝ) * ((b - a) / L) ≤ a + (L : ℝ) * ((b - a) / L) := by nlinarith
  rw [mul_div_cancel₀ _ hL0] at hle; linarith

private lemma panel_Icc_subset {a b : ℝ} {L j : ℕ} (hab : a ≤ b) (hj : j < L) :
    Icc (midpointNode a b L j - (b - a) / (2 * L))
      (midpointNode a b L j + (b - a) / (2 * L)) ⊆ Icc a b :=
  let ⟨h1, _, h3⟩ := panel_bounds hab hj; Icc_subset_Icc h1 h3

private lemma panel_Ioo_subset {a b : ℝ} {L j : ℕ} (hab : a ≤ b) (hj : j < L) :
    Ioo (midpointNode a b L j - (b - a) / (2 * L))
      (midpointNode a b L j + (b - a) / (2 * L)) ⊆ Ioo a b :=
  let ⟨h1, _, h3⟩ := panel_bounds hab hj; Ioo_subset_Ioo h1 h3

private lemma integral_eq_sum_panel {f : ℝ → ℝ} {a b : ℝ} {L : ℕ}
    (hab : a ≤ b) (hL : 0 < L) (hcont : ContinuousOn f (Icc a b)) :
    ∫ x in a..b, f x =
      ∑ j ∈ Finset.range L,
        ∫ x in (midpointNode a b L j - (b - a) / (2 * L))..
            (midpointNode a b L j + (b - a) / (2 * L)), f x := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  let x : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / L)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x) (n := L)
    fun j hj ↦ (hcont.mono (by
      change uIcc (a + (j : ℝ) * ((b - a) / L)) (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / L)) ⊆ Icc a b
      rw [← panel_left_eq, ← panel_right_eq, uIcc_of_le (panel_bounds hab hj).2.1]
      exact panel_Icc_subset hab hj)).intervalIntegrable
  rw [show x 0 = a by simp [x], show x L = b by simp only [x]; rw [mul_div_cancel₀ _ hL0]; ring]
    at hsum
  rw [← hsum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [x, panel_left_eq, panel_right_eq]

private lemma integral_sub_evenTaylorMidpoint_eq_sum_panel {f : ℝ → ℝ} {a b : ℝ} {L K : ℕ}
    (hab : a ≤ b) (hL : 0 < L) (hcont : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, f x) - evenTaylorMidpoint f a b L K =
      ∑ j ∈ Finset.range L,
        ∫ t in (midpointNode a b L j - (b - a) / (2 * L))..
            (midpointNode a b L j + (b - a) / (2 * L)),
          (f t - approxTaylorPoly (fun n ↦ iteratedDeriv n f (midpointNode a b L j)) (2 * K + 1)
            (midpointNode a b L j) t) := by
  rw [show evenTaylorMidpoint f a b L K = taylorMidpoint f a b L (2 * K + 1) by
      rw [taylorMidpoint_eq_evenTaylorMidpoint]; congr 1; omega,
    integral_eq_sum_panel hab hL hcont, taylorMidpoint_eq_sum_integral_approxTaylorPoly,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjL : j < L := Finset.mem_range.mp hj
  have hint_f : IntervalIntegrable f volume
      (midpointNode a b L j - (b - a) / (2 * L)) (midpointNode a b L j + (b - a) / (2 * L)) :=
    (hcont.mono (by rw [uIcc_of_le (panel_bounds hab hjL).2.1]; exact panel_Icc_subset hab hjL)
    ).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint_f
    ((continuous_approxTaylorPoly _ _ _).intervalIntegrable _ _)]

private lemma panel_scale_pow {L : ℕ} (hL : 0 < L) (d : ℝ) (n : ℕ) :
    (L : ℝ) * (2 * (d / (2 * (L : ℝ))) ^ (n + 1)) = d ^ (n + 1) / ((2 : ℝ) ^ n * (L : ℝ) ^ n) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [div_pow, mul_pow, pow_succ (2 : ℝ) n, pow_succ (L : ℝ) n]
  field_simp [hL0, pow_ne_zero n two_ne_zero, pow_ne_zero n hL0]

private lemma abs_sum_range_le_const {g : ℕ → ℝ} {L : ℕ} {B : ℝ} (h : ∀ j < L, |g j| ≤ B) :
    |∑ j ∈ Finset.range L, g j| ≤ (L : ℝ) * B :=
  ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j hj ↦ h j (Finset.mem_range.mp hj))).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

/-! ### Continuous Convergence of Composite Midpoint Sums -/

/-- **Convergence of the composite midpoint rule for continuous functions**: if $a \le b$ and $f$
is continuous on $[a, b]$, then $M_L(f; a, b) \to \int_a^b f(x)\,dx$ as $L \to \infty$. -/
theorem compositeMidpointSum_tendsto_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) :
    Tendsto (fun L : ℕ ↦ compositeMidpointSum f a b L) atTop (nhds (∫ x in a..b, f x)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hba : 0 < b - a := sub_pos.mpr hlt
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hcont) (ε / (2 * (b - a))) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨max 1 N, fun L hL ↦ ?_⟩
    have hLpos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 N) hL)
    have hLreal : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
    have hh_lt : (b - a) / L < δ := (div_lt_iff₀ hLreal).mpr (((div_lt_iff₀ hδ).mp
      (lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_right 1 N) hL))).trans_eq
      (mul_comm _ _))
    rw [Real.dist_eq, abs_sub_comm, integral_eq_sum_panel hab hLpos hcont,
      compositeMidpointSum_eq_sum_midpointNode, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (abs_sum_range_le_const (B := ((b - a) / L) * (ε / (2 * (b - a)))) fun j hjL ↦ ?_
      ).trans_lt ?_
    · set c := midpointNode a b L j; set r := (b - a) / (2 * (L : ℝ))
      have huv : c - r ≤ c + r := by linarith [show 0 ≤ r by positivity]
      have hint_f : IntervalIntegrable f volume (c - r) (c + r) :=
        (hcont.mono (by rw [uIcc_of_le huv]; exact panel_Icc_subset hab hjL)).intervalIntegrable
      rw [show (∫ x in (c - r)..(c + r), f x) - (b - a) / L * f c =
          ∫ x in (c - r)..(c + r), (f x - f c) by
        rw [intervalIntegral.integral_sub hint_f intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]; congr 1; simp only [r]; ring]
      refine ((intervalIntegral.abs_integral_le_integral_abs huv).trans
        (intervalIntegral.integral_mono_on huv (hint_f.sub intervalIntegrable_const).abs
          (intervalIntegrable_const (c := ε / (2 * (b - a)))) fun x hx ↦ ?_)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; simp only [r]; ring)
      have habs : |x - c| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hr_lt : r < δ := by
        have : 0 < (b - a) / L := div_pos hba hLreal
        linarith [show r = ((b - a) / L) / 2 by simp only [r]; ring]
      exact (hδ_spec x (panel_Icc_subset hab hjL hx) c (midpointNode_mem_Icc hab hjL)
        (by rw [Real.dist_eq]; exact habs.trans_lt hr_lt)).le
    · have : (L : ℝ) * ((b - a) / L * (ε / (2 * (b - a)))) = ε / 2 := by
        field_simp [hLreal.ne', hba.ne']
      linarith

/-! ### Quantitative Taylor-Midpoint Error Bounds -/

private lemma approxTaylorPoly_eq_taylorWithinEval_of_contDiffAt {f : ℝ → ℝ} {c t : ℝ} {m : ℕ}
    (hne : c ≠ t) (hf : ContDiffAt ℝ (m + 1 : ℕ) f c) :
    approxTaylorPoly (fun n ↦ iteratedDeriv n f c) m c t =
      taylorWithinEval f m (uIcc c t) c t := by
  rw [← approxTaylorPoly_eq_taylorWithinEval, approxTaylorPoly_def, approxTaylorPoly_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ m)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
    (hf.of_le (by exact_mod_cast hjm)) left_mem_uIcc]

private lemma abs_sub_approxTaylor_lagrange {f : ℝ → ℝ} {c r t B : ℝ} {m : ℕ}
    (hr : 0 ≤ r) (ht : t ∈ Icc (c - r) (c + r))
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Icc (c - r) (c + r)))
    (hbound : ∀ ξ ∈ Ioo (c - r) (c + r), |iteratedDeriv (m + 1) f ξ| ≤ B) :
    |f t - approxTaylorPoly (fun n ↦ iteratedDeriv n f c) m c t| ≤
      B * |t - c| ^ (m + 1) / ((m + 1)! : ℝ) := by
  rcases eq_or_ne c t with rfl | hne
  · simp [approxTaylorPoly_at_center]
  · have hrpos : 0 < r := lt_of_le_of_ne hr fun h ↦ hne (by linarith [ht.1, ht.2, h])
    obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
      (hf.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht))
    have hξ_mem : ξ ∈ Ioo (c - r) (c + r) :=
      ⟨lt_of_le_of_lt (le_min (by linarith) ht.1) hξ.1,
        lt_of_lt_of_le hξ.2 (max_le (by linarith) ht.2)⟩
    have hfac : (0 : ℝ) < ((m + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [approxTaylorPoly_eq_taylorWithinEval_of_contDiffAt hne
      (hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))),
      hlag, abs_div, abs_mul, abs_pow, abs_of_pos hfac]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hbound ξ hξ_mem) (pow_nonneg (abs_nonneg _) _)) hfac.le

/-- **Quantitative error bound for `evenTaylorMidpoint`**: for $a \le b$, $L > 0$,
$f \in C^{2K + 2}([a, b])$, and $|f^{(2K + 2)}(x)| \le B$ on $(a, b)$,
$$\left|\int_a^b f(x)\,dx - E_{L, K}(f; a, b)\right| \le
\frac{B (b - a)^{2K + 3}}{(2K + 3)!\, 2^{2K + 2} L^{2K + 2}}.$$ -/
theorem abs_integral_sub_evenTaylorMidpoint_le {f : ℝ → ℝ} {a b B : ℝ} {L K : ℕ}
    (hab : a ≤ b) (hL : 0 < L) (hf : ContDiffOn ℝ (2 * K + 2 : ℕ) f (Icc a b))
    (hbound : ∀ x ∈ Ioo a b, |iteratedDeriv (2 * K + 2) f x| ≤ B) :
    |(∫ x in a..b, f x) - evenTaylorMidpoint f a b L K| ≤
      B * (b - a) ^ (2 * K + 3) /
        (((2 * K + 3)! : ℝ) * (2 : ℝ) ^ (2 * K + 2) * (L : ℝ) ^ (2 * K + 2)) := by
  rcases eq_or_lt_of_le hab with rfl | _hlt
  · simp
  · rw [integral_sub_evenTaylorMidpoint_eq_sum_panel hab hL hf.continuousOn]
    set r := (b - a) / (2 * (L : ℝ)) with hr_def
    have hr : 0 ≤ r := by positivity
    refine (abs_sum_range_le_const (B := B * (2 * r ^ (2 * K + 3)) / ((2 * K + 3)! : ℝ))
      fun j hjL ↦ ?_).trans_eq ?_
    · set c := midpointNode a b L j
      have huv : c - r ≤ c + r := by linarith
      have hint_f : IntervalIntegrable f volume (c - r) (c + r) :=
        (hf.continuousOn.mono (by rw [uIcc_of_le huv]; exact panel_Icc_subset hab hjL)
        ).intervalIntegrable
      have hint_p : IntervalIntegrable
          (approxTaylorPoly (fun n ↦ iteratedDeriv n f c) (2 * K + 1) c) volume (c - r) (c + r) :=
        (continuous_approxTaylorPoly _ _ _).intervalIntegrable _ _
      refine ((intervalIntegral.abs_integral_le_integral_abs huv).trans
        (intervalIntegral.integral_mono_on huv (hint_f.sub hint_p).abs
          ((by fun_prop : Continuous fun t : ℝ ↦
            B * (t - c) ^ (2 * K + 2) / ((2 * K + 2)! : ℝ)).intervalIntegrable _ _)
          fun t ht ↦ ?_)).trans_eq ?_
      · have heven : |t - c| ^ (2 * K + 2) = (t - c) ^ (2 * K + 2) := by
          rw [show 2 * K + 2 = 2 * (K + 1) by omega, pow_mul, pow_mul, sq_abs]
        simpa only [show 2 * K + 1 + 1 = 2 * K + 2 by omega, heven] using
          abs_sub_approxTaylor_lagrange (m := 2 * K + 1) hr ht
            (hf.mono (panel_Icc_subset hab hjL)) (fun ξ hξ ↦ hbound ξ (panel_Ioo_subset hab hjL hξ))
      · rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
          integral_sub_pow_symm,
          show (-1 : ℝ) ^ (2 * K + 2) = 1 by
            rw [show 2 * K + 2 = 2 * (K + 1) by omega, pow_mul]; norm_num,
          show ((2 * K + 3)! : ℝ) = ((2 * K + 2 : ℕ) + 1 : ℝ) * ((2 * K + 2)! : ℝ) by
            rw [show 2 * K + 3 = (2 * K + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring]
        field_simp [(by positivity : ((2 * K + 2 : ℕ) + 1 : ℝ) ≠ 0),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * K + 2))]
        ring
    · rw [hr_def,
        show (L : ℝ) * (B * (2 * ((b - a) / (2 * (L : ℝ))) ^ (2 * K + 3)) / ((2 * K + 3)! : ℝ)) =
          B * ((L : ℝ) * (2 * ((b - a) / (2 * (L : ℝ))) ^ (2 * K + 3))) / ((2 * K + 3)! : ℝ) by
          ring, panel_scale_pow hL (b - a) (2 * K + 2)]
      ring

/-- **Quantitative error bound for `taylorMidpoint`** of arbitrary order $M$: reduces via parity
collapse to `abs_integral_sub_evenTaylorMidpoint_le` with $K = \lfloor M / 2 \rfloor$. -/
theorem abs_integral_sub_taylorMidpoint_le {f : ℝ → ℝ} {a b B : ℝ} {L M : ℕ}
    (hab : a ≤ b) (hL : 0 < L) (hf : ContDiffOn ℝ (2 * (M / 2) + 2 : ℕ) f (Icc a b))
    (hbound : ∀ x ∈ Ioo a b, |iteratedDeriv (2 * (M / 2) + 2) f x| ≤ B) :
    |(∫ x in a..b, f x) - taylorMidpoint f a b L M| ≤
      B * (b - a) ^ (2 * (M / 2) + 3) /
        (((2 * (M / 2) + 3)! : ℝ) * (2 : ℝ) ^ (2 * (M / 2) + 2) * (L : ℝ) ^ (2 * (M / 2) + 2)) := by
  rw [taylorMidpoint_eq_evenTaylorMidpoint]
  exact abs_integral_sub_evenTaylorMidpoint_le hab hL hf hbound

/-- Unit-interval specialization of `abs_integral_sub_evenTaylorMidpoint_le` on $[0, 1]$. -/
theorem abs_integral_unit_sub_evenTaylorMidpoint_le {f : ℝ → ℝ} {B : ℝ} {L K : ℕ}
    (hL : 0 < L) (hf : ContDiffOn ℝ (2 * K + 2 : ℕ) f (Icc 0 1))
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, |iteratedDeriv (2 * K + 2) f x| ≤ B) :
    |(∫ x in (0 : ℝ)..1, f x) - evenTaylorMidpoint f 0 1 L K| ≤
      B / (((2 * K + 3)! : ℝ) * (2 : ℝ) ^ (2 * K + 2) * (L : ℝ) ^ (2 * K + 2)) := by
  simpa using abs_integral_sub_evenTaylorMidpoint_le (by norm_num : (0 : ℝ) ≤ 1) hL hf hbound

/-! ### Sharp Convergence Theorems for Arbitrary Order $M$ -/

private lemma abs_compositeMidpointSum_le_of_Ioo {g : ℝ → ℝ} {a b C : ℝ} {L : ℕ}
    (hab : a ≤ b) (hg : ∀ t ∈ Ioo a b, |g t| ≤ C) :
    |compositeMidpointSum g a b L| ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · have hC : 0 ≤ C := (abs_nonneg _).trans (hg ((a + b) / 2) ⟨by linarith, by linarith⟩)
      simp only [compositeMidpointSum_zero_steps, abs_zero]
      exact mul_nonneg hC (sub_nonneg.mpr hab)
    · have hh : 0 ≤ (b - a) / L := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg L)
      rw [compositeMidpointSum_eq_sum_midpointNode, abs_mul, abs_of_nonneg hh]
      refine (mul_le_mul_of_nonneg_left
        (abs_sum_range_le_const fun j hj ↦ hg _ (midpointNode_mem_Ioo hlt hj)) hh).trans_eq ?_
      field_simp [Nat.cast_ne_zero.mpr hLpos.ne']

private lemma evenTaylorMidpoint_split_zero (f : ℝ → ℝ) (a b : ℝ) (L K : ℕ) :
    evenTaylorMidpoint f a b L K =
      compositeMidpointSum f a b L +
        ∑ k ∈ Finset.Icc 1 K,
          ((b - a) / (2 * L)) ^ (2 * k) / ((2 * k + 1)! : ℝ) *
            compositeMidpointSum (iteratedDeriv (2 * k) f) a b L := by
  rw [evenTaylorMidpoint_def, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ K),
    show Finset.Ico (0 + 1) (K + 1) = Finset.Icc 1 K by ext n; simp]
  simp only [mul_zero, pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
    iteratedDeriv_zero]

/-- **Sharp convergence of `evenTaylorMidpoint`**: if $a \le b$, $f$ is continuous on $[a, b]$,
and each higher even derivative $f^{(2k)}$ ($1 \le k \le K$) is uniformly bounded on $(a, b)$,
then $E_{L, K}(f; a, b) \to \int_a^b f(x)\,dx$ as $L \to \infty$. -/
theorem evenTaylorMidpoint_tendsto_integral {f : ℝ → ℝ} {a b : ℝ} {K : ℕ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hbound : ∀ k ∈ Finset.Icc 1 K, ∃ C : ℝ, ∀ t ∈ Ioo a b, |iteratedDeriv (2 * k) f t| ≤ C) :
    Tendsto (fun L : ℕ ↦ evenTaylorMidpoint f a b L K) atTop (nhds (∫ x in a..b, f x)) := by
  rw [show (fun L : ℕ ↦ evenTaylorMidpoint f a b L K) = fun L : ℕ ↦
      compositeMidpointSum f a b L + ∑ k ∈ Finset.Icc 1 K,
        ((b - a) / (2 * L)) ^ (2 * k) / ((2 * k + 1)! : ℝ) *
          compositeMidpointSum (iteratedDeriv (2 * k) f) a b L from
      funext fun L ↦ evenTaylorMidpoint_split_zero f a b L K, ← add_zero (∫ x in a..b, f x)]
  refine (compositeMidpointSum_tendsto_integral hab hcont).add ?_
  rw [show (0 : ℝ) = ∑ _k ∈ Finset.Icc 1 K, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun k hk ↦ ?_
  obtain ⟨C, hC⟩ := hbound k hk
  have hk_pos : 0 < 2 * k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hlim : Tendsto (fun L : ℕ ↦ ((b - a) / (2 * (L : ℝ))) ^ (2 * k) / ((2 * k + 1)! : ℝ) *
      (C * (b - a))) atTop (nhds 0) := by
    rw [show (0 : ℝ) = ((0 : ℝ) ^ (2 * k) / ((2 * k + 1)! : ℝ)) * (C * (b - a)) by
      rw [zero_pow hk_pos.ne', zero_div, zero_mul]]
    exact (((tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)).pow (2 * k)).div_const
      _).mul_const _
  refine squeeze_zero_norm (fun L ↦ ?_) hlim
  have hcoeff : 0 ≤ ((b - a) / (2 * (L : ℝ))) ^ (2 * k) / ((2 * k + 1)! : ℝ) :=
    div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff]
  exact mul_le_mul_of_nonneg_left (abs_compositeMidpointSum_le_of_Ioo hab hC) hcoeff

/-- **Sharp convergence of `taylorMidpoint`**: if $a \le b$, $f$ is continuous on $[a, b]$, and
each even derivative $f^{(2k)}$ ($1 \le k \le \lfloor M/2 \rfloor$) is uniformly bounded on
$(a, b)$, then `taylorMidpoint f a b L M` converges to $\int_a^b f(x)\,dx$ as $L \to \infty$. -/
theorem taylorMidpoint_tendsto_integral {f : ℝ → ℝ} {a b : ℝ} {M : ℕ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hbound : ∀ k ∈ Finset.Icc 1 (M / 2),
      ∃ C : ℝ, ∀ t ∈ Ioo a b, |iteratedDeriv (2 * k) f t| ≤ C) :
    Tendsto (fun L : ℕ ↦ taylorMidpoint f a b L M) atTop (nhds (∫ x in a..b, f x)) := by
  simpa only [taylorMidpoint_eq_evenTaylorMidpoint] using
    evenTaylorMidpoint_tendsto_integral hab hcont hbound

/-- For $M \le 1$, `taylorMidpoint f a b L M` converges to $\int_a^b f(x)\,dx$ under continuity
on $[a, b]$ alone, with no differentiability hypothesis. -/
theorem taylorMidpoint_tendsto_integral_of_le_one {f : ℝ → ℝ} {a b : ℝ} {M : ℕ}
    (hab : a ≤ b) (hM : M ≤ 1) (hcont : ContinuousOn f (Icc a b)) :
    Tendsto (fun L : ℕ ↦ taylorMidpoint f a b L M) atTop (nhds (∫ x in a..b, f x)) := by
  refine taylorMidpoint_tendsto_integral hab hcont fun k hk ↦ ?_
  have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega

/-- Convergence of `taylorMidpoint` for any $C^M$ function on $[a, b]$ ($a \le b$). -/
theorem taylorMidpoint_tendsto_integral_of_contDiffOn {f : ℝ → ℝ} {a b : ℝ} {M : ℕ}
    (hab : a ≤ b) (hf : ContDiffOn ℝ M f (Icc a b)) :
    Tendsto (fun L : ℕ ↦ taylorMidpoint f a b L M) atTop (nhds (∫ x in a..b, f x)) := by
  refine taylorMidpoint_tendsto_integral hab hf.continuousOn fun k hk ↦ ?_
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨0, fun _ ht ↦ by simp at ht⟩
  · have hkM : 2 * k ≤ M := by have := (Finset.mem_Icc.mp hk).2; omega
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hkM) (uniqueDiffOn_Icc hlt))
    refine ⟨C, fun t ht ↦ ?_⟩
    have hat : ContDiffAt ℝ (2 * k : ℕ) f t :=
      (hf.contDiffAt (Icc_mem_nhds ht.1 ht.2)).of_le (by exact_mod_cast hkM)
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt) hat (Ioo_subset_Icc_self ht)]
    simpa [Real.norm_eq_abs] using hC t (Ioo_subset_Icc_self ht)

/-- Convergence of `taylorMidpoint` of any order $M$ for every smooth ($C^\infty$) function
$f : \mathbb{R} \to \mathbb{R}$ on $[a, b]$ ($a \le b$). -/
theorem taylorMidpoint_tendsto_integral_of_contDiff_infty {f : ℝ → ℝ} {a b : ℝ} {M : ℕ}
    (hab : a ≤ b) (hf : ContDiff ℝ ∞ f) :
    Tendsto (fun L : ℕ ↦ taylorMidpoint f a b L M) atTop (nhds (∫ x in a..b, f x)) :=
  taylorMidpoint_tendsto_integral_of_contDiffOn hab
    (hf.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))

/-! ### Polynomial Exactness and Sharpness Witnesses -/

/-- **Polynomial exactness of `evenTaylorMidpoint`**: for $L > 0$ and every $n \le 2K + 1$,
`evenTaylorMidpoint` integrates $x \mapsto x^n$ exactly on $[a, b]$. -/
theorem evenTaylorMidpoint_pow (a b : ℝ) {L K n : ℕ} (hL : 0 < L) (hn : n ≤ 2 * K + 1) :
    evenTaylorMidpoint (fun x ↦ x ^ n) a b L K = ∫ x in a..b, x ^ n := by
  have hle : ∀ u v : ℝ, u ≤ v →
      evenTaylorMidpoint (fun x ↦ x ^ n) u v L K = ∫ x in u..v, x ^ n := fun u v huv ↦ by
    have herr := abs_integral_sub_evenTaylorMidpoint_le huv hL
      (by fun_prop : ContDiff ℝ (2 * K + 2 : ℕ) (fun x : ℝ ↦ x ^ n)).contDiffOn
      (B := 0) fun x _ ↦ by
        rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
    simp only [zero_mul, zero_div] at herr
    linarith [abs_nonpos_iff.mp herr]
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · rw [← neg_inj, ← evenTaylorMidpoint_swap, ← intervalIntegral.integral_symm]; exact hle b a hba

/-- **Polynomial exactness of `taylorMidpoint`**: for $L > 0$ and every
$n \le 2 \lfloor M/2 \rfloor + 1$ (in particular $n \le M$), `taylorMidpoint` integrates
$x \mapsto x^n$ exactly on $[a, b]$. -/
theorem taylorMidpoint_pow (a b : ℝ) {L M n : ℕ} (hL : 0 < L) (hn : n ≤ 2 * (M / 2) + 1) :
    taylorMidpoint (fun x ↦ x ^ n) a b L M = ∫ x in a..b, x ^ n := by
  rw [taylorMidpoint_eq_evenTaylorMidpoint]; exact evenTaylorMidpoint_pow a b hL hn

private lemma pow_sub_approxTaylorPoly_eq (c t : ℝ) (m : ℕ) :
    t ^ (m + 1) - approxTaylorPoly (fun n ↦ iteratedDeriv n (fun x : ℝ ↦ x ^ (m + 1)) c) m c t =
      (t - c) ^ (m + 1) := by
  rcases eq_or_ne c t with rfl | hne
  · simp [approxTaylorPoly_at_center]
  · have hcd : ContDiff ℝ (m + 1 : ℕ) (fun x : ℝ ↦ x ^ (m + 1)) := by fun_prop
    obtain ⟨ξ, _, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := m) hne hcd.contDiffOn
    rw [approxTaylorPoly_eq_taylorWithinEval_of_contDiffAt hne hcd.contDiffAt, hlag,
      iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))]

/-- **Exact closed-form error for $x^{2K + 2}$**: for $L > 0$,
$$\int_a^b x^{2K + 2}\,dx - E_{L, K}(x^{2K + 2}; a, b) =
\frac{(b - a)^{2K + 3}}{(2K + 3)\, 2^{2K + 2} L^{2K + 2}}.$$ -/
theorem integral_pow_sub_evenTaylorMidpoint_pow (a b : ℝ) {L : ℕ} (hL : 0 < L) (K : ℕ) :
    (∫ x in a..b, x ^ (2 * K + 2)) - evenTaylorMidpoint (fun x ↦ x ^ (2 * K + 2)) a b L K =
      (b - a) ^ (2 * K + 3) /
        (((2 * K + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * K + 2) * (L : ℝ) ^ (2 * K + 2)) := by
  have hle : ∀ u v : ℝ, u ≤ v →
      (∫ x in u..v, x ^ (2 * K + 2)) - evenTaylorMidpoint (fun x ↦ x ^ (2 * K + 2)) u v L K =
        (v - u) ^ (2 * K + 3) /
          (((2 * K + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * K + 2) * (L : ℝ) ^ (2 * K + 2)) := by
    intro u v huv
    rw [integral_sub_evenTaylorMidpoint_eq_sum_panel huv hL
      (continuous_pow (2 * K + 2)).continuousOn]
    simp_rw [pow_sub_approxTaylorPoly_eq _ _ (2 * K + 1), integral_sub_pow_symm,
      show (-1 : ℝ) ^ (2 * K + 2) = 1 by
        rw [show 2 * K + 2 = 2 * (K + 1) by omega, pow_mul]; norm_num]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (L : ℝ) * ((1 + 1) / ((2 * K + 2 : ℕ) + 1 : ℝ) * ((v - u) / (2 * L)) ^ (2 * K + 3)) =
        ((L : ℝ) * (2 * ((v - u) / (2 * L)) ^ (2 * K + 3))) / ((2 * K + 3 : ℕ) : ℝ) by
        push_cast; ring, panel_scale_pow hL (v - u) (2 * K + 2)]
    ring
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · have h := hle b a hba
    rw [intervalIntegral.integral_symm a b, evenTaylorMidpoint_swap,
      show (a - b) ^ (2 * K + 3) = -((b - a) ^ (2 * K + 3)) by
        rw [show a - b = -(b - a) by ring, Odd.neg_pow ⟨K + 1, by omega⟩], neg_div] at h
    linarith

/-- **Sharpness witness on $[0, 1]$ at $L = 1$**: $f(x) = x^{2K + 2}$ has constant $(2K + 2)$-th
derivative $(2K + 2)!$ and strictly positive error saturating the exact constant in
`abs_integral_unit_sub_evenTaylorMidpoint_le`. -/
theorem integral_unit_pow_sub_evenTaylorMidpoint_one (K : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ (2 * K + 2)) -
        evenTaylorMidpoint (fun x ↦ x ^ (2 * K + 2)) 0 1 1 K =
      ((2 * K + 2)! : ℝ) / (((2 * K + 3)! : ℝ) * (2 : ℝ) ^ (2 * K + 2)) ∧
      0 < (∫ x in (0 : ℝ)..1, x ^ (2 * K + 2)) -
        evenTaylorMidpoint (fun x ↦ x ^ (2 * K + 2)) 0 1 1 K := by
  have heq : (∫ x in (0 : ℝ)..1, x ^ (2 * K + 2)) -
      evenTaylorMidpoint (fun x ↦ x ^ (2 * K + 2)) 0 1 1 K =
      ((2 * K + 2)! : ℝ) / (((2 * K + 3)! : ℝ) * (2 : ℝ) ^ (2 * K + 2)) := by
    rw [integral_pow_sub_evenTaylorMidpoint_pow 0 1 Nat.one_pos K,
      show ((2 * K + 3)! : ℝ) = ((2 * K + 3 : ℕ) : ℝ) * ((2 * K + 2)! : ℝ) by
        rw [show 2 * K + 3 = (2 * K + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * K + 2)),
      pow_ne_zero (2 * K + 2) (two_ne_zero (α := ℝ)),
      Nat.cast_ne_zero.mpr (show 2 * K + 3 ≠ 0 by omega)]
    norm_num
  exact ⟨heq, by rw [heq]; positivity⟩

end Quadrature
