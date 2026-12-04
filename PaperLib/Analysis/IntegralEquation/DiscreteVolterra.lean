module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Discrete Volterra Equations, Abel Summation, and Finite Neumann Resolvents

Triangular summation operators of the first and second kind, existence and uniqueness of forward
substitution solutions when diagonal entries are nonzero, discrete integration by parts (Abel
partial-sum transformation) reducing first-kind equations to second-kind discrete Volterra
equations, nilpotence of strictly lower-triangular Volterra operators, finite Neumann-series
resolvents, left and right discrete Volterra resolvent equations, exact operator inversion
$(I + T)^{-1} = I - R$, and closed-form constant-kernel resolvent formulas.

## Main declarations

- `DiscreteVolterra.lowerTriangularSum`, `DiscreteVolterra.partialSum`,
  `DiscreteVolterra.forwardSubst`: triangular summation operator, integer partial sums, and
  recursive forward-substitution solver.
- `DiscreteVolterra.lowerTriangularSum_forwardSubst`,
  `DiscreteVolterra.eq_forwardSubst_of_lowerTriangularSum`,
  `DiscreteVolterra.existsUnique_lowerTriangularSum`: existence, uniqueness, and linearity of
  solutions to first-kind triangular Volterra equations.
- `DiscreteVolterra.abelDiffKernel`, `DiscreteVolterra.sum_Icc_mul_eq_partialSum_add`,
  `DiscreteVolterra.lowerTriangularSum_eq_abel`: Abel partial-sum transformation to second-kind
  discrete Volterra equations.
- `DiscreteVolterra.strictTriangularOp`, `DiscreteVolterra.iteratedTriangularKernel`,
  `DiscreteVolterra.discreteResolvent`: strictly lower-triangular Volterra operator, iterated
  convolution kernels, rowwise nilpotence, and finite Neumann-series resolvent.
- `DiscreteVolterra.discreteResolvent_add_sum_mul`,
  `DiscreteVolterra.discreteResolvent_add_sum_mul_right`,
  `DiscreteVolterra.strictTriangular_left_inv`, `DiscreteVolterra.strictTriangular_right_inv`,
  `DiscreteVolterra.eq_sub_resolvent_of_add_strictTriangularOp`: left/right discrete Volterra
  resolvent equations and exact $(I + T)^{-1} = I - R$ inversion.
- `DiscreteVolterra.discreteResolvent_const`: exact closed-form geometric resolvent
  $R(N, k) = c (1 - c)^{N - k - 1}$ for constant strictly lower-triangular kernels $K(N, k) = c$.
-/

public section

namespace DiscreteVolterra

/-! ### 1. Triangular Summation and Integer Partial Sums -/

section BasicSums

/-- Lower-triangular summation operator $(A_G a)(n) = \sum_{k=1}^n a_k G(n, k)$ indexed on
positive integers $1 \le k \le n$. -/
def lowerTriangularSum {R : Type*} [Semiring R] (G : ℕ → ℕ → R) (a : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 n, a k * G n k

/-- Definitional unfolding of `DiscreteVolterra.lowerTriangularSum`. -/
theorem lowerTriangularSum_def {R : Type*} [Semiring R] (G : ℕ → ℕ → R) (a : ℕ → R) :
    lowerTriangularSum G a = fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k * G n k := by rfl

@[simp, grind =]
theorem lowerTriangularSum_apply {R : Type*} [Semiring R] (G : ℕ → ℕ → R) (a : ℕ → R) (n : ℕ) :
    lowerTriangularSum G a n = ∑ k ∈ Finset.Icc 1 n, a k * G n k := by rfl

theorem lowerTriangularSum_zero {R : Type*} [Semiring R] (G : ℕ → ℕ → R) (a : ℕ → R) :
    lowerTriangularSum G a 0 = 0 := by
  simp [lowerTriangularSum_apply]

/-- Evaluation of `lowerTriangularSum` at $n = 1$. -/
theorem lowerTriangularSum_one {R : Type*} [Semiring R] (G : ℕ → ℕ → R) (a : ℕ → R) :
    lowerTriangularSum G a 1 = a 1 * G 1 1 := by
  simp [lowerTriangularSum_apply]

/-- Splitting off the diagonal term $k = n$ in `lowerTriangularSum` for $n \ge 1$. -/
theorem lowerTriangularSum_eq_sum_Icc_sub_one_add {R : Type*} [Semiring R] (G : ℕ → ℕ → R)
    (a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    lowerTriangularSum G a n =
      (∑ k ∈ Finset.Icc 1 (n - 1), a k * G n k) + a n * G n n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [lowerTriangularSum_apply, Nat.add_sub_cancel, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

/-- Summatory partial sum $A(n) = \sum_{k=1}^n a_k$ with $A(0) = 0$. -/
def partialSum {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) : M :=
  ∑ k ∈ Finset.Icc 1 n, a k

/-- Definitional unfolding of `DiscreteVolterra.partialSum`. -/
theorem partialSum_def {M : Type*} [AddCommMonoid M] (a : ℕ → M) :
    partialSum a = fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k := by rfl

@[simp, grind =]
theorem partialSum_apply {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) :
    partialSum a n = ∑ k ∈ Finset.Icc 1 n, a k := by rfl

theorem partialSum_zero {M : Type*} [AddCommMonoid M] (a : ℕ → M) : partialSum a 0 = 0 := by
  simp [partialSum_apply]

/-- Evaluation of `partialSum` at $n = 1$. -/
theorem partialSum_one {M : Type*} [AddCommMonoid M] (a : ℕ → M) : partialSum a 1 = a 1 := by
  simp [partialSum_apply]

/-- One-step recurrence $A(n + 1) = A(n) + a_{n + 1}$ for `partialSum`. -/
theorem partialSum_succ {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a (n + 1) := by
  rw [partialSum_apply, partialSum_apply, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

/-- Backward difference $A(n) - A(n - 1) = a_n$ for $n \ge 1$. -/
theorem partialSum_sub_partialSum_pred {G : Type*} [AddCommGroup G] (a : ℕ → G) {n : ℕ}
    (hn : 1 ≤ n) : partialSum a n - partialSum a (n - 1) = a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, partialSum_succ, add_sub_cancel_left]

end BasicSums

/-! ### 2. Forward Substitution for First-Kind Triangular Equations -/

section ForwardSubstitution

/-- Recursive forward-substitution solver for the triangular system
$\sum_{k=1}^n a_k G(n, k) = r(n)$ ($n \ge 1$), normalized by $a_0 = 0$. -/
def forwardSubst {K : Type*} [Field K] (G : ℕ → ℕ → K) (r : ℕ → K) : ℕ → K
  | 0 => 0
  | n + 1 =>
    (G (n + 1) (n + 1))⁻¹ *
      (r (n + 1) - ∑ k ∈ (Finset.Icc 1 n).attach, forwardSubst G r k.1 * G (n + 1) k.1)
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (Finset.mem_Icc.mp k.2).2

@[simp, grind =]
theorem forwardSubst_zero {K : Type*} [Field K] (G : ℕ → ℕ → K) (r : ℕ → K) :
    forwardSubst G r 0 = 0 := by
  rw [forwardSubst]

/-- Clean step equation for `forwardSubst` at $n + 1$. -/
theorem forwardSubst_succ {K : Type*} [Field K] (G : ℕ → ℕ → K) (r : ℕ → K) (n : ℕ) :
    forwardSubst G r (n + 1) =
      (G (n + 1) (n + 1))⁻¹ *
        (r (n + 1) - ∑ k ∈ Finset.Icc 1 n, forwardSubst G r k * G (n + 1) k) := by
  rw [forwardSubst, Finset.sum_attach (Finset.Icc 1 n) (fun k ↦ forwardSubst G r k * G (n + 1) k)]

/-- Step equation for `forwardSubst` at any positive index $n \ge 1$. -/
theorem forwardSubst_of_pos {K : Type*} [Field K] (G : ℕ → ℕ → K) (r : ℕ → K) {n : ℕ}
    (hn : 1 ≤ n) :
    forwardSubst G r n =
      (G n n)⁻¹ * (r n - ∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G r k * G n k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, forwardSubst_succ]

/-- Initial value $a_1 = G(1, 1)^{-1} r(1)$ of `forwardSubst`. -/
theorem forwardSubst_one {K : Type*} [Field K] (G : ℕ → ℕ → K) (r : ℕ → K) :
    forwardSubst G r 1 = (G 1 1)⁻¹ * r 1 := by
  simp [forwardSubst_succ]

/-- When every diagonal entry $G(n, n)$ ($n \ge 1$) is nonzero, `forwardSubst G r` solves
$\sum_{k=1}^n a_k G(n, k) = r(n)$ for all $n \ge 1$. -/
theorem lowerTriangularSum_forwardSubst {K : Type*} [Field K] {G : ℕ → ℕ → K}
    (hG : ∀ n, 1 ≤ n → G n n ≠ 0) (r : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    lowerTriangularSum G (forwardSubst G r) n = r n := by
  rw [lowerTriangularSum_eq_sum_Icc_sub_one_add G _ hn, forwardSubst_of_pos G r hn]
  have hnn : G n n ≠ 0 := hG n hn
  calc
    (∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G r k * G n k) +
        (G n n)⁻¹ * (r n - ∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G r k * G n k) * G n n
      = (∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G r k * G n k) +
          ((G n n)⁻¹ * G n n) *
            (r n - ∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G r k * G n k) := by ring
    _ = r n := by rw [inv_mul_cancel₀ hnn]; ring

/-- Prefix uniqueness: any sequence solving $\sum_{k=1}^m a_k G(m, k) = r(m)$ for $1 \le m \le N$
agrees with `forwardSubst G r` on $1 \le n \le N$. -/
theorem eq_forwardSubst_of_lowerTriangularSum {K : Type*} [Field K] {G : ℕ → ℕ → K}
    (hG : ∀ n, 1 ≤ n → G n n ≠ 0) {a r : ℕ → K} {N : ℕ}
    (ha : ∀ m, 1 ≤ m → m ≤ N → lowerTriangularSum G a m = r m) :
    ∀ n, 1 ≤ n → n ≤ N → a n = forwardSubst G r n := by
  intro n hn1 hnN
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsum := ha n hn1 hnN
    rw [lowerTriangularSum_eq_sum_Icc_sub_one_add G a hn1] at hsum
    have hprev :
        ∑ k ∈ Finset.Icc 1 (n - 1), a k * G n k =
          ∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G r k * G n k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      have hlt : k < n := Nat.lt_of_le_of_lt hkn (Nat.sub_lt hn1 Nat.one_pos)
      rw [ih k hlt hk1 (le_trans (le_of_lt hlt) hnN)]
    rw [hprev] at hsum
    have han : a n * G n n = r n - ∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G r k * G n k :=
      eq_sub_of_add_eq' hsum
    rw [forwardSubst_of_pos G r hn1]
    calc
      a n = a n * G n n * (G n n)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (hG n hn1), mul_one]
      _ = (G n n)⁻¹ * (r n - ∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G r k * G n k) := by
        rw [han, mul_comm]

/-- Global existence and uniqueness of the solution to a first-kind triangular Volterra system
with nonvanishing diagonal, normalized by $a_0 = 0$. -/
theorem existsUnique_lowerTriangularSum {K : Type*} [Field K] {G : ℕ → ℕ → K}
    (hG : ∀ n, 1 ≤ n → G n n ≠ 0) (r : ℕ → K) :
    ∃! a : ℕ → K, a 0 = 0 ∧ ∀ n, 1 ≤ n → lowerTriangularSum G a n = r n := by
  refine ⟨forwardSubst G r,
    ⟨forwardSubst_zero G r, fun n hn ↦ lowerTriangularSum_forwardSubst hG r hn⟩, ?_⟩
  rintro a ⟨ha0, ha⟩
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ha0.trans (forwardSubst_zero G r).symm
  · exact eq_forwardSubst_of_lowerTriangularSum hG (fun m hm _ ↦ ha m hm) n hn le_rfl

/-- Homogeneous forcing $r = 0$ yields the zero sequence under `forwardSubst`. -/
@[simp]
theorem forwardSubst_zero_right {K : Type*} [Field K] (G : ℕ → ℕ → K) :
    forwardSubst G (0 : ℕ → K) = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact forwardSubst_zero G 0
    · rw [forwardSubst_of_pos G 0 hn, Pi.zero_apply]
      have h0 : ∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G 0 k * G n k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hlt : k < n := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 (Nat.sub_lt hn Nat.one_pos)
        rw [ih k hlt, Pi.zero_apply, zero_mul]
      rw [h0, sub_zero, mul_zero]

/-- Additivity of `forwardSubst` in the right-hand side forcing $r$. -/
theorem forwardSubst_add {K : Type*} [Field K] (G : ℕ → ℕ → K) (r₁ r₂ : ℕ → K) (n : ℕ) :
    forwardSubst G (r₁ + r₂) n = forwardSubst G r₁ n + forwardSubst G r₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [forwardSubst_of_pos G (r₁ + r₂) hn, forwardSubst_of_pos G r₁ hn,
        forwardSubst_of_pos G r₂ hn, Pi.add_apply]
      have hsum :
          ∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G (r₁ + r₂) k * G n k =
            (∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G r₁ k * G n k) +
              ∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G r₂ k * G n k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < n := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 (Nat.sub_lt hn Nat.one_pos)
        rw [ih k hlt, add_mul]
      rw [hsum]
      ring

/-- Scalar linearity of `forwardSubst` in the right-hand side forcing $r$. -/
theorem forwardSubst_smul {K : Type*} [Field K] (G : ℕ → ℕ → K) (c : K) (r : ℕ → K) (n : ℕ) :
    forwardSubst G (fun k ↦ c * r k) n = c * forwardSubst G r n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [forwardSubst_of_pos G _ hn, forwardSubst_of_pos G r hn]
      have hsum :
          ∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G (fun m ↦ c * r m) k * G n k =
            c * ∑ k ∈ Finset.Icc 1 (n - 1), forwardSubst G r k * G n k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < n := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 (Nat.sub_lt hn Nat.one_pos)
        rw [ih k hlt, mul_assoc]
      rw [hsum]
      ring

end ForwardSubstitution

/-! ### 3. Abel Partial-Sum Transformation to Second-Kind Discrete Volterra Form -/

section AbelTransformation

/-- Discrete partial difference kernel $K(n, k) = G(n, k) - G(n, k + 1)$ in the second variable. -/
def abelDiffKernel {R : Type*} [Ring R] (G : ℕ → ℕ → R) (n k : ℕ) : R :=
  G n k - G n (k + 1)

/-- Definitional unfolding of `DiscreteVolterra.abelDiffKernel`. -/
theorem abelDiffKernel_def {R : Type*} [Ring R] (G : ℕ → ℕ → R) :
    abelDiffKernel G = fun n k ↦ G n k - G n (k + 1) := by rfl

@[simp, grind =]
theorem abelDiffKernel_apply {R : Type*} [Ring R] (G : ℕ → ℕ → R) (n k : ℕ) :
    abelDiffKernel G n k = G n k - G n (k + 1) := by rfl

/-- Summation by parts (Abel transformation) on $\{1, \dots, N\}$ for $N \ge 1$:
$\sum_{k=1}^N a_k f(k) = A(N) f(N) + \sum_{k=1}^{N-1} A(k) (f(k) - f(k + 1))$. -/
theorem sum_Icc_mul_eq_partialSum_add {R : Type*} [Ring R] (a f : ℕ → R) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, a k * f k =
      partialSum a N * f N + ∑ k ∈ Finset.Icc 1 (N - 1), partialSum a k * (f k - f (k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have htop : m + 1 + 1 - 1 = m + 1 := Nat.add_sub_cancel (m + 1) 1
    have hprev : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (m + 1)), ih hm1, hprev, htop,
      Finset.sum_Icc_succ_top hm1, partialSum_succ a (m + 1)]
    simp only [add_mul, mul_sub]
    abel

/-- Abel identity converting the first-kind triangular operator `lowerTriangularSum` into the
diagonal term plus the strictly lower-triangular discrete Volterra operator with kernel
`abelDiffKernel G`. -/
theorem lowerTriangularSum_eq_abel {R : Type*} [CommRing R] (G : ℕ → ℕ → R) (a : ℕ → R) {N : ℕ}
    (hN : 1 ≤ N) :
    lowerTriangularSum G a N =
      partialSum a N * G N N +
        ∑ k ∈ Finset.Icc 1 (N - 1), abelDiffKernel G N k * partialSum a k := by
  rw [lowerTriangularSum_apply, sum_Icc_mul_eq_partialSum_add a (G N) hN]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [abelDiffKernel_apply, mul_comm]

end AbelTransformation

/-! ### 4. Strictly Lower-Triangular Volterra Operators and Finite Neumann Resolvents -/

section DiscreteResolvent

/-- Strictly lower-triangular discrete Volterra operator
$(T_K u)(N) = \sum_{k=1}^{N-1} K(N, k) u(k)$. -/
def strictTriangularOp {R : Type*} [Semiring R] (K : ℕ → ℕ → R) (u : ℕ → R) (N : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 (N - 1), K N k * u k

/-- Definitional unfolding of `DiscreteVolterra.strictTriangularOp`. -/
theorem strictTriangularOp_def {R : Type*} [Semiring R] (K : ℕ → ℕ → R) (u : ℕ → R) :
    strictTriangularOp K u = fun N ↦ ∑ k ∈ Finset.Icc 1 (N - 1), K N k * u k := by rfl

@[simp, grind =]
theorem strictTriangularOp_apply {R : Type*} [Semiring R] (K : ℕ → ℕ → R) (u : ℕ → R) (N : ℕ) :
    strictTriangularOp K u N = ∑ k ∈ Finset.Icc 1 (N - 1), K N k * u k := by rfl

theorem strictTriangularOp_zero {R : Type*} [Semiring R] (K : ℕ → ℕ → R) (u : ℕ → R) :
    strictTriangularOp K u 0 = 0 := by
  simp [strictTriangularOp_apply]

theorem strictTriangularOp_one {R : Type*} [Semiring R] (K : ℕ → ℕ → R) (u : ℕ → R) :
    strictTriangularOp K u 1 = 0 := by
  simp [strictTriangularOp_apply]

/-- Iterated strictly lower-triangular convolution kernels $K^{\star m}(N, k)$ ($m \ge 1$), with
$K^{\star 0} = 0$ and $K^{\star 1}(N, k) = K(N, k)$ on $1 \le k < N$. -/
def iteratedTriangularKernel {R : Type*} [Semiring R] (K : ℕ → ℕ → R) : ℕ → ℕ → ℕ → R
  | 0, _, _ => 0
  | 1, N, k => if 1 ≤ k ∧ k < N then K N k else 0
  | m + 2, N, k =>
    if 1 ≤ k then ∑ j ∈ Finset.Icc (k + 1) (N - 1), K N j * iteratedTriangularKernel K (m + 1) j k
    else 0

@[simp, grind =]
theorem iteratedTriangularKernel_zero {R : Type*} [Semiring R] (K : ℕ → ℕ → R) (N k : ℕ) :
    iteratedTriangularKernel K 0 N k = 0 := by rfl

/-- Evaluation of the first iterated kernel $K^{\star 1}$. -/
theorem iteratedTriangularKernel_one {R : Type*} [Semiring R] (K : ℕ → ℕ → R) (N k : ℕ) :
    iteratedTriangularKernel K 1 N k = if 1 ≤ k ∧ k < N then K N k else 0 := by rfl

/-- Left-step recurrence for `iteratedTriangularKernel` at order $m + 2$ when $1 \le k$. -/
theorem iteratedTriangularKernel_succ_succ_of_pos {R : Type*} [Semiring R] (K : ℕ → ℕ → R)
    (m N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedTriangularKernel K (m + 2) N k =
      ∑ j ∈ Finset.Icc (k + 1) (N - 1), K N j * iteratedTriangularKernel K (m + 1) j k := by
  simp [iteratedTriangularKernel, hk]

@[simp]
theorem iteratedTriangularKernel_zero_right {R : Type*} [Semiring R] (K : ℕ → ℕ → R) (m N : ℕ) :
    iteratedTriangularKernel K m N 0 = 0 := by
  cases m with
  | zero => simp [iteratedTriangularKernel]
  | succ m => cases m <;> simp [iteratedTriangularKernel]

/-- Rowwise nilpotence: $K^{\star m}(N, k) = 0$ whenever $N < k + m$. -/
theorem iteratedTriangularKernel_eq_zero_of_lt {R : Type*} [Semiring R] (K : ℕ → ℕ → R) :
    ∀ m N k : ℕ, N < k + m → iteratedTriangularKernel K m N k = 0
  | 0, N, k, _ => iteratedTriangularKernel_zero K N k
  | 1, N, k, h => by
    rw [iteratedTriangularKernel_one, ite_eq_right_iff]
    rintro ⟨_, hkN⟩
    omega
  | m + 2, N, k, h => by
    by_cases hk : 1 ≤ k
    · rw [iteratedTriangularKernel_succ_succ_of_pos K m N hk]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hkj, hjN⟩
      have hj_lt : j < k + (m + 1) := by omega
      rw [iteratedTriangularKernel_eq_zero_of_lt K (m + 1) j k hj_lt, mul_zero]
    · simp [iteratedTriangularKernel, hk]

/-- Uniform left-step convolution identity for all $m \ge 1$ and $k \ge 1$:
$\sum_{j = k + 1}^{N - 1} K(N, j) K^{\star m}(j, k) = K^{\star (m + 1)}(N, k)$. -/
theorem sum_mul_iteratedTriangularKernel {R : Type*} [Semiring R] (K : ℕ → ℕ → R) {m : ℕ}
    (hm : 1 ≤ m) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc (k + 1) (N - 1), K N j * iteratedTriangularKernel K m j k =
      iteratedTriangularKernel K (m + 1) N k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (iteratedTriangularKernel_succ_succ_of_pos K d N hk).symm

private lemma sum_triangular_swap {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (k N : ℕ) :
    ∑ i ∈ Finset.Icc (k + 1) (N - 1), ∑ j ∈ Finset.Icc (k + 1) (i - 1), f i j =
      ∑ j ∈ Finset.Icc (k + 1) (N - 1), ∑ i ∈ Finset.Icc (j + 1) (N - 1), f i j := by
  have h1 :
      ∑ i ∈ Finset.Icc (k + 1) (N - 1), ∑ j ∈ Finset.Icc (k + 1) (i - 1), f i j =
        ∑ i ∈ Finset.Icc (k + 1) (N - 1),
          ∑ j ∈ Finset.Icc (k + 1) (N - 1), if j < i then f i j else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hki, hiN⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  have h2 :
      ∑ j ∈ Finset.Icc (k + 1) (N - 1), ∑ i ∈ Finset.Icc (j + 1) (N - 1), f i j =
        ∑ j ∈ Finset.Icc (k + 1) (N - 1),
          ∑ i ∈ Finset.Icc (k + 1) (N - 1), if j < i then f i j else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hkj, hjN⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  rw [h1, h2, Finset.sum_comm]

/-- Right-step convolution identity for all $m \ge 1$ and $k \ge 1$:
$\sum_{j = k + 1}^{N - 1} K^{\star m}(N, j) K(j, k) = K^{\star (m + 1)}(N, k)$. -/
theorem sum_iteratedTriangularKernel_mul {R : Type*} [Semiring R] (K : ℕ → ℕ → R) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (N : ℕ) {k : ℕ}, 1 ≤ k →
      ∑ j ∈ Finset.Icc (k + 1) (N - 1), iteratedTriangularKernel K m N j * K j k =
        iteratedTriangularKernel K (m + 1) N k
  | 0, hm, _, _, _ => absurd hm (Nat.not_le_of_gt Nat.one_pos)
  | 1, _, N, k, hk => by
    rw [iteratedTriangularKernel_succ_succ_of_pos K 0 N hk]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hkj, hjN⟩
    have hj1 : 1 ≤ j := by omega
    have hjlt : j < N := by omega
    have hklt : k < j := by omega
    simp [iteratedTriangularKernel_one, hj1, hjlt, hk, hklt]
  | m + 2, _, N, k, hk => by
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have lhs_eq :
        ∑ j ∈ Finset.Icc (k + 1) (N - 1), iteratedTriangularKernel K (m + 2) N j * K j k =
          ∑ j ∈ Finset.Icc (k + 1) (N - 1),
            ∑ i ∈ Finset.Icc (j + 1) (N - 1),
              K N i * (iteratedTriangularKernel K (m + 1) i j * K j k) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := by
        have := (Finset.mem_Icc.mp hj).1
        omega
      rw [iteratedTriangularKernel_succ_succ_of_pos K m N hj1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    rw [lhs_eq, ← sum_triangular_swap]
    rw [iteratedTriangularKernel_succ_succ_of_pos K (m + 1) N hk]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.mul_sum, sum_iteratedTriangularKernel_mul K hm1 i hk]

/-- Finite Neumann-series discrete Volterra resolvent
$R(N, k) = \sum_{m = 1}^{N - k} (-1)^{m - 1} K^{\star m}(N, k)$. -/
def discreteResolvent {R : Type*} [Ring R] (K : ℕ → ℕ → R) (N k : ℕ) : R :=
  ∑ m ∈ Finset.Icc 1 (N - k), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K m N k

/-- Definitional unfolding of `DiscreteVolterra.discreteResolvent`. -/
theorem discreteResolvent_def {R : Type*} [Ring R] (K : ℕ → ℕ → R) :
    discreteResolvent K = fun N k ↦
      ∑ m ∈ Finset.Icc 1 (N - k), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K m N k := by rfl

@[simp, grind =]
theorem discreteResolvent_apply {R : Type*} [Ring R] (K : ℕ → ℕ → R) (N k : ℕ) :
    discreteResolvent K N k =
      ∑ m ∈ Finset.Icc 1 (N - k), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K m N k := by rfl

/-- Strictly lower-triangular support of `discreteResolvent`: $R(N, k) = 0$ when $N \le k$. -/
theorem discreteResolvent_eq_zero_of_le {R : Type*} [Ring R] (K : ℕ → ℕ → R) {N k : ℕ}
    (h : N ≤ k) : discreteResolvent K N k = 0 := by
  rw [discreteResolvent_apply, Nat.sub_eq_zero_of_le h]
  simp

theorem discreteResolvent_zero_right {R : Type*} [Ring R] (K : ℕ → ℕ → R) (N : ℕ) :
    discreteResolvent K N 0 = 0 := by
  rw [discreteResolvent_apply]
  exact Finset.sum_eq_zero fun m _ ↦ by simp

/-- Extending the Neumann-series upper summation limit to any $M \ge N - k$ leaves
`discreteResolvent K N k` unchanged by rowwise nilpotence. -/
theorem discreteResolvent_eq_sum_Icc_of_le {R : Type*} [Ring R] (K : ℕ → ℕ → R) {N k M : ℕ}
    (hM : N - k ≤ M) :
    discreteResolvent K N k =
      ∑ m ∈ Finset.Icc 1 M, (-1 : R) ^ (m - 1) * iteratedTriangularKernel K m N k := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · rw [discreteResolvent_zero_right]
    exact (Finset.sum_eq_zero fun m _ ↦ by simp).symm
  · rw [discreteResolvent_apply]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) fun m hm hnot ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm1, _⟩
    have hgt : N - k < m := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hm1, Nat.le_of_not_lt hle⟩)
    have hlt : N < k + m := by omega
    rw [iteratedTriangularKernel_eq_zero_of_lt K m N k hlt, mul_zero]

/-- Left discrete Volterra resolvent equation for $1 \le k < N$:
$R(N, k) + \sum_{j = k + 1}^{N - 1} K(N, j) R(j, k) = K(N, k)$. -/
theorem discreteResolvent_add_sum_mul {R : Type*} [CommRing R] (K : ℕ → ℕ → R) {N k : ℕ}
    (hk : 1 ≤ k) (hkN : k < N) :
    discreteResolvent K N k +
        ∑ j ∈ Finset.Icc (k + 1) (N - 1), K N j * discreteResolvent K j k = K N k := by
  set L := N - k with hL_def
  have hL1 : 1 ≤ L := Nat.sub_pos_of_lt hkN
  have hconv :
      ∑ j ∈ Finset.Icc (k + 1) (N - 1), K N j * discreteResolvent K j k =
        ∑ m ∈ Finset.Icc 1 L, (-1 : R) ^ (m - 1) * iteratedTriangularKernel K (m + 1) N k := by
    have hexp :
        ∑ j ∈ Finset.Icc (k + 1) (N - 1), K N j * discreteResolvent K j k =
          ∑ j ∈ Finset.Icc (k + 1) (N - 1),
            ∑ m ∈ Finset.Icc 1 L,
              (-1 : R) ^ (m - 1) * (K N j * iteratedTriangularKernel K m j k) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjL : j - k ≤ L := by
        have hjN := (Finset.mem_Icc.mp hj).2
        omega
      rw [discreteResolvent_eq_sum_Icc_of_le K hjL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.mul_sum, sum_mul_iteratedTriangularKernel K (Finset.mem_Icc.mp hm).1 N hk]
  rw [hconv, discreteResolvent_apply]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hL1
  rw [← hL_def, hd]
  have hconv_trim :
      ∑ m ∈ Finset.Icc 1 (d + 1), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K (m + 1) N k =
        ∑ m ∈ Finset.Icc 1 d, (-1 : R) ^ (m - 1) * iteratedTriangularKernel K (m + 1) N k := by
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 d),
      iteratedTriangularKernel_eq_zero_of_lt K (d + 1 + 1) N k (by omega), mul_zero, add_zero]
  rw [hconv_trim]
  have hshift :
      ∑ m ∈ Finset.Icc 1 d, (-1 : R) ^ (m - 1) * iteratedTriangularKernel K (m + 1) N k =
        -∑ m ∈ Finset.Icc 2 (d + 1), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K m N k := by
    have hbij :
        ∑ m ∈ Finset.Icc 2 (d + 1), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K m N k =
          ∑ m ∈ Finset.Icc 1 d, (-1 : R) ^ m * iteratedTriangularKernel K (m + 1) N k := by
      refine Finset.sum_nbij (fun m ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
        dsimp only at heq
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Nat.add_sub_cancel m 1⟩
      · intro m hm
        have h1 := (Finset.mem_Icc.mp hm).1
        have hm_sub : m - 1 + 1 = m := by omega
        rw [hm_sub]
    rw [hbij, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  have hsplit :
      ∑ m ∈ Finset.Icc 1 (d + 1), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K m N k =
        iteratedTriangularKernel K 1 N k +
          ∑ m ∈ Finset.Icc 2 (d + 1), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K m N k := by
    have hdisj : Disjoint (Finset.Icc 1 1) (Finset.Icc 2 (d + 1)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have := (Finset.mem_Icc.mp hm1).2
      have := (Finset.mem_Icc.mp hm2).1
      omega
    have hunion : Finset.Icc 1 1 ∪ Finset.Icc 2 (d + 1) = Finset.Icc 1 (d + 1) := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
    simp
  have h1 : iteratedTriangularKernel K 1 N k = K N k := by
    simp [iteratedTriangularKernel_one, hk, hkN]
  rw [hsplit, hshift, h1]
  ring

/-- Right discrete Volterra resolvent equation for $1 \le k < N$:
$R(N, k) + \sum_{j = k + 1}^{N - 1} R(N, j) K(j, k) = K(N, k)$. -/
theorem discreteResolvent_add_sum_mul_right {R : Type*} [CommRing R] (K : ℕ → ℕ → R) {N k : ℕ}
    (hk : 1 ≤ k) (hkN : k < N) :
    discreteResolvent K N k +
        ∑ j ∈ Finset.Icc (k + 1) (N - 1), discreteResolvent K N j * K j k = K N k := by
  set L := N - k with hL_def
  have hL1 : 1 ≤ L := Nat.sub_pos_of_lt hkN
  have hconv :
      ∑ j ∈ Finset.Icc (k + 1) (N - 1), discreteResolvent K N j * K j k =
        ∑ m ∈ Finset.Icc 1 L, (-1 : R) ^ (m - 1) * iteratedTriangularKernel K (m + 1) N k := by
    have hexp :
        ∑ j ∈ Finset.Icc (k + 1) (N - 1), discreteResolvent K N j * K j k =
          ∑ j ∈ Finset.Icc (k + 1) (N - 1),
            ∑ m ∈ Finset.Icc 1 L,
              (-1 : R) ^ (m - 1) * (iteratedTriangularKernel K m N j * K j k) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjL : N - j ≤ L := by
        have hkj := (Finset.mem_Icc.mp hj).1
        omega
      rw [discreteResolvent_eq_sum_Icc_of_le K hjL, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.mul_sum, sum_iteratedTriangularKernel_mul K (Finset.mem_Icc.mp hm).1 N hk]
  rw [hconv, discreteResolvent_apply]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hL1
  rw [← hL_def, hd]
  have hconv_trim :
      ∑ m ∈ Finset.Icc 1 (d + 1), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K (m + 1) N k =
        ∑ m ∈ Finset.Icc 1 d, (-1 : R) ^ (m - 1) * iteratedTriangularKernel K (m + 1) N k := by
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 d),
      iteratedTriangularKernel_eq_zero_of_lt K (d + 1 + 1) N k (by omega), mul_zero, add_zero]
  rw [hconv_trim]
  have hshift :
      ∑ m ∈ Finset.Icc 1 d, (-1 : R) ^ (m - 1) * iteratedTriangularKernel K (m + 1) N k =
        -∑ m ∈ Finset.Icc 2 (d + 1), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K m N k := by
    have hbij :
        ∑ m ∈ Finset.Icc 2 (d + 1), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K m N k =
          ∑ m ∈ Finset.Icc 1 d, (-1 : R) ^ m * iteratedTriangularKernel K (m + 1) N k := by
      refine Finset.sum_nbij (fun m ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
        dsimp only at heq
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Nat.add_sub_cancel m 1⟩
      · intro m hm
        have h1 := (Finset.mem_Icc.mp hm).1
        have hm_sub : m - 1 + 1 = m := by omega
        rw [hm_sub]
    rw [hbij, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hm).1
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  have hsplit :
      ∑ m ∈ Finset.Icc 1 (d + 1), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K m N k =
        iteratedTriangularKernel K 1 N k +
          ∑ m ∈ Finset.Icc 2 (d + 1), (-1 : R) ^ (m - 1) * iteratedTriangularKernel K m N k := by
    have hdisj : Disjoint (Finset.Icc 1 1) (Finset.Icc 2 (d + 1)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have := (Finset.mem_Icc.mp hm1).2
      have := (Finset.mem_Icc.mp hm2).1
      omega
    have hunion : Finset.Icc 1 1 ∪ Finset.Icc 2 (d + 1) = Finset.Icc 1 (d + 1) := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
    simp
  have h1 : iteratedTriangularKernel K 1 N k = K N k := by
    simp [iteratedTriangularKernel_one, hk, hkN]
  rw [hsplit, hshift, h1]
  ring

/-- Operator right-inverse identity $(I + T_K)(I - T_R) f = f$ at every $N \in \mathbb{N}$. -/
theorem strictTriangular_right_inv {R : Type*} [CommRing R] (K : ℕ → ℕ → R) (f : ℕ → R) (N : ℕ) :
    let u := fun n ↦ f n - strictTriangularOp (discreteResolvent K) f n
    u N + strictTriangularOp K u N = f N := by
  dsimp only
  simp only [strictTriangularOp_apply]
  have hexp :
      ∑ j ∈ Finset.Icc 1 (N - 1),
          K N j * (f j - ∑ k ∈ Finset.Icc 1 (j - 1), discreteResolvent K j k * f k) =
        (∑ j ∈ Finset.Icc 1 (N - 1), K N j * f j) -
          ∑ j ∈ Finset.Icc 1 (N - 1),
            ∑ k ∈ Finset.Icc 1 (j - 1), K N j * discreteResolvent K j k * f k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, sum_triangular_swap (fun j k ↦ K N j * discreteResolvent K j k * f k) 0 N]
  simp only [zero_add]
  have hinner :
      ∑ k ∈ Finset.Icc 1 (N - 1),
          ∑ j ∈ Finset.Icc (k + 1) (N - 1), K N j * discreteResolvent K j k * f k =
        (∑ k ∈ Finset.Icc 1 (N - 1), K N k * f k) -
          ∑ k ∈ Finset.Icc 1 (N - 1), discreteResolvent K N k * f k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hklt : k < N := by omega
    rw [← Finset.sum_mul, ← sub_mul]
    congr 1
    exact eq_sub_of_add_eq' (discreteResolvent_add_sum_mul K hk1 hklt)
  rw [hinner]
  ring

/-- Operator left-inverse identity $(I - T_R)(I + T_K) u = u$ at every $N \in \mathbb{N}$. -/
theorem strictTriangular_left_inv {R : Type*} [CommRing R] (K : ℕ → ℕ → R) (u : ℕ → R) (N : ℕ) :
    let f := fun n ↦ u n + strictTriangularOp K u n
    f N - strictTriangularOp (discreteResolvent K) f N = u N := by
  dsimp only
  simp only [strictTriangularOp_apply]
  have hexp :
      ∑ j ∈ Finset.Icc 1 (N - 1),
          discreteResolvent K N j * (u j + ∑ k ∈ Finset.Icc 1 (j - 1), K j k * u k) =
        (∑ j ∈ Finset.Icc 1 (N - 1), discreteResolvent K N j * u j) +
          ∑ j ∈ Finset.Icc 1 (N - 1),
            ∑ k ∈ Finset.Icc 1 (j - 1), discreteResolvent K N j * K j k * u k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, sum_triangular_swap (fun j k ↦ discreteResolvent K N j * K j k * u k) 0 N]
  simp only [zero_add]
  have hinner :
      ∑ k ∈ Finset.Icc 1 (N - 1),
          ∑ j ∈ Finset.Icc (k + 1) (N - 1), discreteResolvent K N j * K j k * u k =
        (∑ k ∈ Finset.Icc 1 (N - 1), K N k * u k) -
          ∑ k ∈ Finset.Icc 1 (N - 1), discreteResolvent K N k * u k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hklt : k < N := by omega
    rw [← Finset.sum_mul, ← sub_mul]
    congr 1
    exact eq_sub_of_add_eq' (discreteResolvent_add_sum_mul_right K hk1 hklt)
  rw [hinner]
  ring

/-- Prefix inversion equivalence for second-kind discrete Volterra equations:
$(I + T_K) u = f$ on $\{1, \dots, M\}$ if and only if $u = (I - T_R) f$ on $\{1, \dots, M\}$. -/
theorem eq_sub_resolvent_of_add_strictTriangularOp {R : Type*} [CommRing R] (K : ℕ → ℕ → R)
    (u f : ℕ → R) (M : ℕ) :
    (∀ N, 1 ≤ N → N ≤ M → u N + strictTriangularOp K u N = f N) ↔
      (∀ N, 1 ≤ N → N ≤ M → u N = f N - strictTriangularOp (discreteResolvent K) f N) := by
  constructor
  · intro h N hN1 hNM
    have hinv := strictTriangular_left_inv K u N
    dsimp only at hinv
    rw [← hinv, h N hN1 hNM]
    congr 1
    rw [strictTriangularOp_apply, strictTriangularOp_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hkM : k ≤ M := by omega
    rw [h k hk1 hkM]
  · intro h N hN1 hNM
    have hinv := strictTriangular_right_inv K f N
    dsimp only at hinv
    rw [← hinv]
    have huN := h N hN1 hNM
    rw [huN]
    congr 1
    rw [strictTriangularOp_apply, strictTriangularOp_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hkM : k ≤ M := by omega
    rw [h k hk1 hkM]

/-- Uniqueness of the discrete Volterra resolvent: any kernel satisfying the left resolvent
equation on $1 \le k < N$ coincides with `discreteResolvent K` on $1 \le k < N$. -/
theorem eq_discreteResolvent_of_add_sum_mul {R : Type*} [CommRing R] (K R' : ℕ → ℕ → R)
    (hR' : ∀ N k, 1 ≤ k → k < N →
      R' N k + ∑ j ∈ Finset.Icc (k + 1) (N - 1), K N j * R' j k = K N k)
    {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    R' N k = discreteResolvent K N k := by
  suffices ∀ d N k : ℕ, N - k = d → 1 ≤ k → k < N → R' N k = discreteResolvent K N k from
    this (N - k) N k rfl hk hkN
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro N k hd hk1 hlt
    have eq1 := hR' N k hk1 hlt
    have eq2 := discreteResolvent_add_sum_mul K hk1 hlt
    have hsum :
        ∑ j ∈ Finset.Icc (k + 1) (N - 1), K N j * R' j k =
          ∑ j ∈ Finset.Icc (k + 1) (N - 1), K N j * discreteResolvent K j k := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hkj, hjN⟩
      have hjk_lt : j - k < d := by omega
      have hkj_lt : k < j := by omega
      rw [ih (j - k) hjk_lt j k rfl hk1 hkj_lt]
    rw [hsum] at eq1
    calc
      R' N k = K N k - ∑ j ∈ Finset.Icc (k + 1) (N - 1), K N j * discreteResolvent K j k :=
        eq_sub_of_add_eq eq1
      _ = discreteResolvent K N k := (eq_sub_of_add_eq eq2).symm

private lemma one_sub_pow_add_geom_sum {R : Type*} [CommRing R] (c : R) (d : ℕ) :
    (1 - c) ^ d + ∑ r ∈ Finset.range d, c * (1 - c) ^ r = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc
      (1 - c) ^ d * (1 - c) + ((∑ r ∈ Finset.range d, c * (1 - c) ^ r) + c * (1 - c) ^ d)
        = (1 - c) ^ d + ∑ r ∈ Finset.range d, c * (1 - c) ^ r := by ring
      _ = 1 := ih

/-- Closed-form geometric resolvent for any constant kernel $K(N, k) = c$:
$R(N, k) = c (1 - c)^{N - k - 1}$ for all $1 \le k < N$. -/
theorem discreteResolvent_const {R : Type*} [CommRing R] (c : R) {N k : ℕ} (hk : 1 ≤ k)
    (hkN : k < N) :
    discreteResolvent (fun _ _ ↦ c) N k = c * (1 - c) ^ (N - k - 1) := by
  symm
  refine eq_discreteResolvent_of_add_sum_mul (fun _ _ ↦ c)
    (fun m j ↦ c * (1 - c) ^ (m - j - 1)) ?_ hk hkN
  intro m j hj1 hjm
  set d := m - j - 1 with hd_def
  have hbij :
      ∑ i ∈ Finset.Icc (j + 1) (m - 1), c * (c * (1 - c) ^ (i - j - 1)) =
        c * ∑ r ∈ Finset.range d, c * (1 - c) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun i ↦ i - j - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
      dsimp only at heq
      omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_range] at hr
      refine ⟨j + 1 + r, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro i _
      dsimp only
  rw [hbij]
  calc
    c * (1 - c) ^ d + c * ∑ r ∈ Finset.range d, c * (1 - c) ^ r
      = c * ((1 - c) ^ d + ∑ r ∈ Finset.range d, c * (1 - c) ^ r) := by ring
    _ = c * 1 := by rw [one_sub_pow_add_geom_sum]
    _ = c := mul_one c

end DiscreteResolvent

end DiscreteVolterra

