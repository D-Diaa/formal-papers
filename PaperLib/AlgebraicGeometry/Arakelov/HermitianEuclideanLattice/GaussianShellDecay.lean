module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.NumberTheory.GeometryOfNumbers.LatticeCounting
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Gillet–Soulé Gaussian Shell Decomposition and Lattice-Point Comparison

Let $E$ be a finite-dimensional real normed space of dimension $n = \dim_{\mathbb{R}} E$ and let
$L \subseteq E$ be a discrete $\mathbb{Z}$-submodule. In Arakelov geometry (Gillet and Soulé 1991,
Lemma 2 and Theorem 1), passing between the continuous archimedean theta invariant
$\log \sum_{x \in L} \exp(-\pi \lVert x \rVert^2)$ and the discrete short-vector count
$\log \#(L \cap \overline{B}(0, 1))$ requires an upper bound of the form
\[
  \sum_{x \in L} \exp(-\pi \lVert x \rVert^2) \le C_n \, \#\bigl(L \cap \overline{B}(0, 1)\bigr)
\]
whose multiplicative constant $C_n = \sum_{m = 0}^{\infty} (2(m + 1))^n \exp(-\pi m^2)$ depends
solely on the ambient dimension $n$, independent of the covolume, rank, or successive minima of $L$.

This module develops the Gillet–Soulé Gaussian shell-comparison machinery:
1. The $n$-dimensional shell series `ZLattice.gsShellTerm`, universal constant
   `ZLattice.gsShellConst`, and logarithmic offset `ZLattice.gsShellLogOffset`, with strict lower
   bounds, strict monotonicity, and elementary geometric-series upper bounds
   $C_n \le 2^{n + 1} \exp(n^2 / 4)$.
2. The integer shell partition $S_m(B)$ of dilates of an origin-symmetric convex set $B \subseteq E$
   and its cardinality bound via Henk's doubling inequality
   `ZLattice.ncard_smul_inter_le_of_convex_symm`.
3. The abstract Gillet–Soulé shell-comparison theorem (`ZLattice.tsum_le_gsShellConst_mul_ncard`),
   yielding unconditional summability and
   $\sum_{x \in L} w(x) \le C_{\dim_{\mathbb{R}} E} \, \#(L \cap B)$.
4. Closed-ball (arbitrary radius $R > 0$) and supremum-norm box $[-1, 1]^\iota$ specializations and
   their uniform two-sided logarithmic theta sandwiches.
5. Concrete $\mathbb{Z} \subseteq \mathbb{R}$ witnesses and three sharpness counterexamples showing
   necessity of origin-symmetry and of the shell-decay hypothesis.

## Main declarations

- `ZLattice.gsShellTerm`, `ZLattice.gsShellConst`, `ZLattice.gsShellLogOffset`: shell series term
  $(2(m + 1))^n \exp(-\pi m^2)$, universal constant $C_n$, and logarithmic offset $c_n = \log C_n$.
- `ZLattice.summable_gsShellTerm`, `ZLattice.gsShellConst_gt_two_pow`,
  `ZLattice.gsShellConst_ge_two_pow`, `ZLattice.gsShellConst_ge_one`, `ZLattice.gsShellConst_mono`,
  `ZLattice.gsShellConst_strictMono`, `ZLattice.gsShellConst_le_two_pow_succ_mul_exp`,
  `ZLattice.gsShellLogOffset_nonneg`, `ZLattice.gsShellLogOffset_le`: convergence, monotonicity, and
  explicit upper and lower bounds on $C_n$ and $c_n$.
- `ZLattice.gsShell_existsUnique_shell`, `ZLattice.gsShell_ncard_shell_le`: unique shell membership
  and Henk doubling bound for each lattice shell.
- `ZLattice.gsShell_finset_sum_le_mul_ncard`, `ZLattice.gsShell_summable_of_decay`,
  `ZLattice.tsum_le_gsShellConst_mul_ncard`, `ZLattice.gsShell_tsum_le_of_isBounded`,
  `ZLattice.gsShell_log_tsum_le_add_log_ncard`: Gillet–Soulé abstract shell comparison.
- `ZLattice.gsShell_summable_exp_neg_pi_norm_sq`,
  `ZLattice.gsShell_exp_neg_pi_mul_ncard_closedBall_le_tsum`,
  `ZLattice.gsShell_tsum_exp_neg_pi_norm_sq_le_mul_ncard_closedBall`,
  `ZLattice.gsShell_abs_log_tsum_sub_log_ncard_closedBall_le`,
  `ZLattice.gsShell_abs_log_tsum_div_sq_sub_log_ncard_closedBall_le`,
  `ZLattice.gsShell_abs_log_tsum_sub_log_ncard_pi_Icc_le`: closed-ball and sup-box theta bounds.
- `ZLattice.gsShell_ncard_span_one_inter_closedBall`, `ZLattice.gsShell_span_one_tsum_bounds`,
  `ZLattice.gsShell_span_one_abs_log_tsum_sub_log_three_le`,
  `ZLattice.gsShell_exists_counterexample_without_symm`,
  `ZLattice.gsShell_not_le_shifted_Icc_span_one`,
  `ZLattice.gsShell_not_le_singleton_zero_scaled_span`: $\mathbb{Z} \subseteq \mathbb{R}$ witnesses
  and sharpness counterexamples.
-/

@[expose] public section

open Module Set Submodule
open scoped Pointwise Topology

namespace ZLattice

section ShellSeries

/-- The `m`-th term `(2 (m + 1))^n exp(-π m^2)` of the `n`-dimensional Gillet–Soulé shell series. -/
noncomputable def gsShellTerm (n m : ℕ) : ℝ :=
  ((2 * (m + 1) : ℝ) ^ n) * Real.exp (-Real.pi * (m : ℝ) ^ 2)

/-- The `n`-dimensional Gillet–Soulé universal constant `C_n = ∑' m, gsShellTerm n m`. -/
noncomputable def gsShellConst (n : ℕ) : ℝ := ∑' m : ℕ, gsShellTerm n m

/-- The `n`-dimensional Gillet–Soulé logarithmic offset `c_n = log C_n`. -/
noncomputable def gsShellLogOffset (n : ℕ) : ℝ := Real.log (gsShellConst n)

/-- At `m = 0`, the initial Gillet–Soulé shell term equals `2 ^ n`. -/
@[simp] theorem gsShellTerm_zero_right (n : ℕ) : gsShellTerm n 0 = (2 : ℝ) ^ n := by
  simp [gsShellTerm]

/-- In ambient dimension `n = 0`, the `m`-th Gillet–Soulé shell term equals `exp(-π m^2)`. -/
@[simp] theorem gsShellTerm_zero_left (m : ℕ) :
    gsShellTerm 0 m = Real.exp (-Real.pi * (m : ℝ) ^ 2) := by
  simp [gsShellTerm]

/-- Every Gillet–Soulé shell term is strictly positive. -/
theorem gsShellTerm_pos (n m : ℕ) : 0 < gsShellTerm n m := by
  unfold gsShellTerm
  exact mul_pos (pow_pos (by positivity) n) (Real.exp_pos _)

/-- Every Gillet–Soulé shell term is nonnegative. -/
theorem gsShellTerm_nonneg (n m : ℕ) : 0 ≤ gsShellTerm n m := (gsShellTerm_pos n m).le

/-- Monotonicity of `gsShellTerm n m` in the ambient dimension `n`. -/
theorem gsShellTerm_mono_left {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (m : ℕ) :
    gsShellTerm n₁ m ≤ gsShellTerm n₂ m := by
  unfold gsShellTerm
  have h1 : (1 : ℝ) ≤ (2 * (m + 1) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 h) (Real.exp_pos _).le

/-- Strict monotonicity of `gsShellTerm n m` in the ambient dimension `n`. -/
theorem gsShellTerm_strictMono_left (m : ℕ) : StrictMono (fun n ↦ gsShellTerm n m) := by
  intro n₁ n₂ h
  unfold gsShellTerm
  have h1 : (1 : ℝ) < (2 * (m + 1) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ h1 h) (Real.exp_pos _)

private lemma nat_cast_le_sq (m : ℕ) : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
  rcases m with _ | k
  · norm_num
  · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith

/-- Elementary geometric-series majorant `gsShellTerm n m ≤ 2^n exp(n^2 / 4) (exp (-1))^m`. -/
theorem gsShellTerm_le_geom (n m : ℕ) :
    gsShellTerm n m ≤ ((2 : ℝ) ^ n * Real.exp ((n : ℝ) ^ 2 / 4)) * (Real.exp (-1)) ^ m := by
  unfold gsShellTerm
  have hm_exp : (m : ℝ) + 1 ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
  have hm_pow : ((m : ℝ) + 1) ^ n ≤ Real.exp ((n : ℝ) * (m : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) hm_exp n).trans_eq (Real.exp_nat_mul (m : ℝ) n).symm
  have h2pow : ((2 * (m + 1) : ℝ) ^ n) ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) * (m : ℝ)) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hm_pow (by positivity)
  have hexp_quad : (n : ℝ) * (m : ℝ) - Real.pi * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 4 - (m : ℝ) := by
    have hpi := mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg (m : ℝ))
    nlinarith [nat_cast_le_sq m, sq_nonneg ((m : ℝ) - (n : ℝ) / 2)]
  have hpow_neg : (Real.exp (-1)) ^ m = Real.exp (-(m : ℝ)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  calc ((2 * (m + 1) : ℝ) ^ n) * Real.exp (-Real.pi * (m : ℝ) ^ 2)
      ≤ ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * (m : ℝ))) * Real.exp (-Real.pi * (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h2pow (Real.exp_pos _).le
    _ = (2 : ℝ) ^ n * Real.exp ((n : ℝ) * (m : ℝ) - Real.pi * (m : ℝ) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) ^ 2 / 4 - (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_quad) (by positivity)
    _ = ((2 : ℝ) ^ n * Real.exp ((n : ℝ) ^ 2 / 4)) * (Real.exp (-1)) ^ m := by
        rw [sub_eq_add_neg, Real.exp_add, hpow_neg, mul_assoc]

/-- Unconditional summability of the `n`-dimensional Gillet–Soulé shell series `gsShellTerm n`. -/
theorem summable_gsShellTerm (n : ℕ) : Summable (gsShellTerm n) := by
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  exact Summable.of_nonneg_of_le (gsShellTerm_nonneg n) (gsShellTerm_le_geom n)
    ((summable_geometric_of_lt_one (Real.exp_pos (-1)).le hlt).mul_left _)

/-- Decomposition of `gsShellConst n` into `2 ^ n` plus the positive tail over `m + 1`. -/
theorem gsShellConst_eq_two_pow_add_tsum_succ (n : ℕ) :
    gsShellConst n = (2 : ℝ) ^ n + ∑' m : ℕ, gsShellTerm n (m + 1) := by
  rw [gsShellConst, (summable_gsShellTerm n).tsum_eq_zero_add, gsShellTerm_zero_right]

/-- Strict lower bound `2 ^ n < gsShellConst n` coming from the positive `m = 1` shell term. -/
theorem gsShellConst_gt_two_pow (n : ℕ) : (2 : ℝ) ^ n < gsShellConst n := by
  unfold gsShellConst
  have hsum := (summable_gsShellTerm n).sum_le_tsum ({0, 1} : Finset ℕ)
    (fun m _ ↦ gsShellTerm_nonneg n m)
  rw [Finset.sum_pair zero_ne_one, gsShellTerm_zero_right] at hsum
  linarith [gsShellTerm_pos n 1]

/-- Universal lower bound `2 ^ n ≤ gsShellConst n`. -/
theorem gsShellConst_ge_two_pow (n : ℕ) : (2 : ℝ) ^ n ≤ gsShellConst n :=
  (gsShellConst_gt_two_pow n).le

/-- Strict lower bound `1 < gsShellConst n` for every ambient dimension `n`. -/
theorem gsShellConst_gt_one (n : ℕ) : 1 < gsShellConst n :=
  lt_of_le_of_lt (one_le_pow₀ (by norm_num)) (gsShellConst_gt_two_pow n)

/-- Universal lower bound `1 ≤ gsShellConst n` for every ambient dimension `n`. -/
theorem gsShellConst_ge_one (n : ℕ) : 1 ≤ gsShellConst n := (gsShellConst_gt_one n).le

/-- Positivity of the Gillet–Soulé shell constant `gsShellConst n`. -/
theorem gsShellConst_pos (n : ℕ) : 0 < gsShellConst n :=
  lt_trans zero_lt_one (gsShellConst_gt_one n)

/-- Nonnegativity of the Gillet–Soulé shell constant `gsShellConst n`. -/
theorem gsShellConst_nonneg (n : ℕ) : 0 ≤ gsShellConst n := (gsShellConst_pos n).le

/-- Monotonicity of `gsShellConst n` in the ambient dimension `n`. -/
theorem gsShellConst_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : gsShellConst n₁ ≤ gsShellConst n₂ :=
  (summable_gsShellTerm n₁).tsum_le_tsum (gsShellTerm_mono_left h) (summable_gsShellTerm n₂)

/-- Strict monotonicity of `gsShellConst` in the ambient dimension `n`. -/
theorem gsShellConst_strictMono : StrictMono gsShellConst := by
  intro n₁ n₂ h
  rw [gsShellConst_eq_two_pow_add_tsum_succ n₁, gsShellConst_eq_two_pow_add_tsum_succ n₂]
  have hpow : (2 : ℝ) ^ n₁ < (2 : ℝ) ^ n₂ := pow_lt_pow_right₀ (by norm_num) h
  have htail := ((summable_gsShellTerm n₁).comp_injective Nat.succ_injective).tsum_le_tsum
    (fun m ↦ gsShellTerm_mono_left h.le (m + 1))
    ((summable_gsShellTerm n₂).comp_injective Nat.succ_injective)
  linarith

/-- Geometric-series upper bound `gsShellConst n ≤ 2^n exp(n^2 / 4) / (1 - exp(-1))`. -/
theorem gsShellConst_le_div_one_sub_exp_neg_one (n : ℕ) :
    gsShellConst n ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) ^ 2 / 4) / (1 - Real.exp (-1)) := by
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hgeom := summable_geometric_of_lt_one (Real.exp_pos (-1)).le hlt
  calc gsShellConst n
      ≤ ∑' m : ℕ, ((2 : ℝ) ^ n * Real.exp ((n : ℝ) ^ 2 / 4)) * (Real.exp (-1)) ^ m :=
        (summable_gsShellTerm n).tsum_le_tsum (gsShellTerm_le_geom n) (hgeom.mul_left _)
    _ = ((2 : ℝ) ^ n * Real.exp ((n : ℝ) ^ 2 / 4)) * (1 - Real.exp (-1))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos (-1)).le hlt]
    _ = (2 : ℝ) ^ n * Real.exp ((n : ℝ) ^ 2 / 4) / (1 - Real.exp (-1)) :=
        (div_eq_mul_inv _ _).symm

/-- Closed-form elementary upper bound `gsShellConst n ≤ 2^(n + 1) exp(n^2 / 4)`. -/
theorem gsShellConst_le_two_pow_succ_mul_exp (n : ℕ) :
    gsShellConst n ≤ (2 : ℝ) ^ (n + 1) * Real.exp ((n : ℝ) ^ 2 / 4) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hem1 : Real.exp (-1) ≤ 1 / 2 := by nlinarith [Real.exp_pos (-1)]
  have hinv_le : (1 - Real.exp (-1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc gsShellConst n
      ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) ^ 2 / 4) * (1 - Real.exp (-1))⁻¹ := by
        rw [← div_eq_mul_inv]
        exact gsShellConst_le_div_one_sub_exp_neg_one n
    _ ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) ^ 2 / 4) * 2 :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = (2 : ℝ) ^ (n + 1) * Real.exp ((n : ℝ) ^ 2 / 4) := by
        rw [pow_succ]
        ring

/-- Exponentiating `gsShellLogOffset n` recovers `gsShellConst n`. -/
@[simp] theorem gsShellLogOffset_exp (n : ℕ) : Real.exp (gsShellLogOffset n) = gsShellConst n :=
  Real.exp_log (gsShellConst_pos n)

/-- Strict positivity of `gsShellLogOffset n`. -/
theorem gsShellLogOffset_pos (n : ℕ) : 0 < gsShellLogOffset n :=
  Real.log_pos (gsShellConst_gt_one n)

/-- Nonnegativity of `gsShellLogOffset n`. -/
theorem gsShellLogOffset_nonneg (n : ℕ) : 0 ≤ gsShellLogOffset n := (gsShellLogOffset_pos n).le

/-- Strict lower bound `n * log 2 < gsShellLogOffset n`. -/
theorem gsShellLogOffset_gt_mul_log_two (n : ℕ) : (n : ℝ) * Real.log 2 < gsShellLogOffset n := by
  have hlog := Real.log_lt_log (by positivity) (gsShellConst_gt_two_pow n)
  rwa [Real.log_pow] at hlog

/-- Lower bound `n * log 2 ≤ gsShellLogOffset n`. -/
theorem gsShellLogOffset_ge_mul_log_two (n : ℕ) : (n : ℝ) * Real.log 2 ≤ gsShellLogOffset n :=
  (gsShellLogOffset_gt_mul_log_two n).le

/-- Monotonicity of `gsShellLogOffset n` in `n`. -/
theorem gsShellLogOffset_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    gsShellLogOffset n₁ ≤ gsShellLogOffset n₂ :=
  Real.log_le_log (gsShellConst_pos n₁) (gsShellConst_mono h)

/-- Strict monotonicity of `gsShellLogOffset` in `n`. -/
theorem gsShellLogOffset_strictMono : StrictMono gsShellLogOffset := fun _ _ h ↦
  Real.log_lt_log (gsShellConst_pos _) (gsShellConst_strictMono h)

/-- Explicit quadratic upper bound `gsShellLogOffset n ≤ (n + 1) * log 2 + n^2 / 4`. -/
theorem gsShellLogOffset_le (n : ℕ) :
    gsShellLogOffset n ≤ ((n + 1 : ℕ) : ℝ) * Real.log 2 + (n : ℝ) ^ 2 / 4 := by
  calc Real.log (gsShellConst n)
      ≤ Real.log ((2 : ℝ) ^ (n + 1) * Real.exp ((n : ℝ) ^ 2 / 4)) :=
        Real.log_le_log (gsShellConst_pos n) (gsShellConst_le_two_pow_succ_mul_exp n)
    _ = ((n + 1 : ℕ) : ℝ) * Real.log 2 + (n : ℝ) ^ 2 / 4 := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]

end ShellSeries

section ShellComparison

private lemma zero_mem_of_convex_symm_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : Set E} (hBc : Convex ℝ B) (hBs : ∀ x ∈ B, -x ∈ B) (hBne : B.Nonempty) :
    (0 : E) ∈ B := by
  obtain ⟨x, hx⟩ := hBne
  have h0 : (0 : E) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) := by
    rw [smul_neg, add_neg_cancel]
  rw [h0]
  exact hBc hx (hBs x hx) (by positivity) (by positivity) (by norm_num)

private lemma smul_mono_of_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : Set E} (hBc : Convex ℝ B) (h0 : (0 : E) ∈ B) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a • B ⊆ b • B := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rintro _ ⟨u, hu, rfl⟩
  have hratio0 : 0 ≤ a / b := div_nonneg ha.le hb.le
  have hratio1 : a / b ≤ 1 := (div_le_one hb).2 hab
  have hvB : (1 - a / b) • (0 : E) + (a / b) • u ∈ B :=
    hBc h0 hu (sub_nonneg.2 hratio1) hratio0 (sub_add_cancel _ _)
  rw [smul_zero, zero_add] at hvB
  refine ⟨(a / b) • u, hvB, ?_⟩
  dsimp only
  rw [smul_smul, mul_div_cancel₀ _ hb.ne']

/-- **Integer shell partition for origin-symmetric convex sets**: if `B ⊆ E` is nonempty, convex,
and symmetric about `0`, then every vector `x ∈ ⋃ k : ℕ, ((k + 1 : ℕ) : ℝ) • B` belongs to a
unique integer shell `S_m(B) = {x | x ∈ (m + 1) • B ∧ (m = 0 ∨ x ∉ m • B)}`. -/
theorem gsShell_existsUnique_shell {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : Set E} (hBc : Convex ℝ B) (hBs : ∀ x ∈ B, -x ∈ B) (hBne : B.Nonempty)
    {x : E} (hx : x ∈ ⋃ k : ℕ, ((k + 1 : ℕ) : ℝ) • B) :
    ∃! m : ℕ, x ∈ ((m + 1 : ℕ) : ℝ) • B ∧ (m = 0 ∨ x ∉ (m : ℝ) • B) := by
  classical
  have h0B : (0 : E) ∈ B := zero_mem_of_convex_symm_nonempty hBc hBs hBne
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hx
  have hex : ∃ k : ℕ, x ∈ ((k + 1 : ℕ) : ℝ) • B := ⟨k₀, hk₀⟩
  let m₀ : ℕ := Nat.find hex
  have hm₀_mem : x ∈ ((m₀ + 1 : ℕ) : ℝ) • B := Nat.find_spec hex
  have hm₀_min : m₀ = 0 ∨ x ∉ (m₀ : ℝ) • B := by
    rcases Nat.eq_zero_or_pos m₀ with hm0 | hmpos
    · exact Or.inl hm0
    · right
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
      have hj_lt : j < m₀ := by omega
      have hnot := Nat.find_min hex hj_lt
      have hcast : ((j + 1 : ℕ) : ℝ) = (m₀ : ℝ) := by exact_mod_cast hj.symm
      rwa [hcast] at hnot
  refine ⟨m₀, ⟨hm₀_mem, hm₀_min⟩, fun m ⟨hm_mem, hm_prev⟩ ↦ ?_⟩
  rcases lt_trichotomy m m₀ with hlt | rfl | hgt
  · exfalso
    exact Nat.find_min hex hlt hm_mem
  · rfl
  · exfalso
    have hm_ne : m ≠ 0 := by omega
    have hm_not : x ∉ (m : ℝ) • B := hm_prev.resolve_left hm_ne
    have hle : ((m₀ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m₀ + 1 ≤ m)
    have hpos : (0 : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := by positivity
    exact hm_not (smul_mono_of_zero_mem hBc h0B hpos hle hm₀_mem)

private lemma eq_zero_of_le_exp_neg_pi_sq {y : ℝ} (hy0 : 0 ≤ y)
    (h : ∀ m : ℕ, 1 ≤ m → y ≤ Real.exp (-Real.pi * (m : ℝ) ^ 2)) : y = 0 := by
  by_contra hy_ne
  have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy_ne)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (1 - Real.log y))
  have hm1 : 1 < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hm_ge : 1 ≤ m := by exact_mod_cast hm1.le
  have hm_log : 1 - Real.log y < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hpi_sq : (m : ℝ) ^ 2 ≤ Real.pi * (m : ℝ) ^ 2 := by
    nlinarith [Real.two_le_pi, sq_nonneg (m : ℝ)]
  have hexp_lt : -Real.pi * (m : ℝ) ^ 2 < Real.log y := by linarith [nat_cast_le_sq m]
  exact (not_le_of_gt ((Real.exp_lt_exp.2 hexp_lt).trans_eq (Real.exp_log hy_pos))) (h m hm_ge)

section NormedComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma ncard_inter_succ_smul_le (L : Submodule ℤ E) [DiscreteTopology L]
    {B : Set E} (hBc : Convex ℝ B) (hBs : ∀ x ∈ B, -x ∈ B) (m : ℕ)
    (hfin : ((L : Set E) ∩ ((m + 1 : ℕ) : ℝ) • B).Finite) :
    ((L : Set E) ∩ ((m + 1 : ℕ) : ℝ) • B).ncard ≤
      (2 * (m + 1)) ^ finrank ℝ E * ((L : Set E) ∩ B).ncard := by
  have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hdoub := ncard_smul_inter_le_of_convex_symm L hBc hBs h1 hfin
  have hceil : Nat.ceil (2 * ((m + 1 : ℕ) : ℝ)) = 2 * (m + 1) := by
    have hcast : 2 * ((m + 1 : ℕ) : ℝ) = ((2 * (m + 1) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast, Nat.ceil_natCast]
  rwa [hceil] at hdoub

/-- **Henk doubling bound for a single Gillet–Soulé shell**. -/
theorem gsShell_ncard_shell_le (L : Submodule ℤ E) [DiscreteTopology L]
    {B : Set E} (hBc : Convex ℝ B) (hBs : ∀ x ∈ B, -x ∈ B) (m : ℕ)
    (hfin : ((L : Set E) ∩ ((m + 1 : ℕ) : ℝ) • B).Finite) :
    ({x ∈ (L : Set E) | x ∈ ((m + 1 : ℕ) : ℝ) • B ∧ (m = 0 ∨ x ∉ (m : ℝ) • B)}).ncard ≤
      (2 * (m + 1)) ^ finrank ℝ E * ((L : Set E) ∩ B).ncard := by
  have hsub : {x ∈ (L : Set E) | x ∈ ((m + 1 : ℕ) : ℝ) • B ∧ (m = 0 ∨ x ∉ (m : ℝ) • B)} ⊆
      (L : Set E) ∩ ((m + 1 : ℕ) : ℝ) • B := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  exact (Set.ncard_le_ncard hsub hfin).trans (ncard_inter_succ_smul_le L hBc hBs m hfin)

/-- **Finite-partial-sum Gillet–Soulé shell bound**: every `F : Finset L` satisfies
`∑ x ∈ F, w x ≤ gsShellConst (finrank ℝ E) * ((L ∩ B).ncard : ℝ)`. -/
theorem gsShell_finset_sum_le_mul_ncard (L : Submodule ℤ E) [DiscreteTopology L]
    {B : Set E} (hBc : Convex ℝ B) (hBs : ∀ x ∈ B, -x ∈ B)
    (hfin : ∀ m : ℕ, 1 ≤ m → ((L : Set E) ∩ (m : ℝ) • B).Finite)
    {w : E → ℝ} (hw_nonneg : ∀ x ∈ L, 0 ≤ w x) (hw_le_one : ∀ x ∈ L, w x ≤ 1)
    (hw_decay : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ L,
      x ∉ (m : ℝ) • B → w x ≤ Real.exp (-Real.pi * (m : ℝ) ^ 2))
    (F : Finset L) :
    ∑ x ∈ F, w x ≤ gsShellConst (finrank ℝ E) * (((L : Set E) ∩ B).ncard : ℝ) := by
  classical
  let P : L → Prop := fun x ↦ ∃ k : ℕ, (x : E) ∈ ((k + 1 : ℕ) : ℝ) • B
  have hsplit : ∑ x ∈ F, w x =
      (∑ x ∈ F.filter P, w x) + ∑ x ∈ F.filter (fun x ↦ ¬ P x), w x :=
    (Finset.sum_filter_add_sum_filter_not F P _).symm
  have hout : ∑ x ∈ F.filter (fun x ↦ ¬ P x), w x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnot : ¬ P x := (Finset.mem_filter.1 hx).2
    refine eq_zero_of_le_exp_neg_pi_sq (hw_nonneg x.1 x.2) fun m hm ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact hw_decay (k + 1) hm x.1 x.2 (fun hmem ↦ hnot ⟨k, hmem⟩)
  rw [hsplit, hout, add_zero]
  set Fin : Finset L := F.filter P
  let idx : L → ℕ := fun x ↦ if hx : P x then Nat.find hx else 0
  let M : ℕ := Fin.sup idx + 1
  have hmaps : ∀ x ∈ Fin, idx x ∈ Finset.range M := fun x hx ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hx))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ m ∈ Finset.range M,
      ∑ x ∈ Fin.filter (fun x ↦ idx x = m), w x ≤
        gsShellTerm (finrank ℝ E) m * (((L : Set E) ∩ B).ncard : ℝ) := by
    intro m _
    set Fm : Finset L := Fin.filter (fun x ↦ idx x = m)
    have hw_m : ∀ x ∈ Fm, w x ≤ Real.exp (-Real.pi * (m : ℝ) ^ 2) := by
      intro x hx
      obtain ⟨hxFin, hidx⟩ := Finset.mem_filter.1 hx
      have hxP : P x := (Finset.mem_filter.1 hxFin).2
      have hfind : Nat.find hxP = m := by simpa [idx, hxP] using hidx
      rcases m with _ | k
      · simpa using hw_le_one x.1 x.2
      · exact hw_decay (k + 1) (Nat.succ_pos k) x.1 x.2 (Nat.find_min hxP (by omega))
    have hcard_m : Fm.card ≤ (2 * (m + 1)) ^ finrank ℝ E * ((L : Set E) ∩ B).ncard := by
      have himg_sub : ((Fm.image (Subtype.val : L → E) : Finset E) : Set E) ⊆
          (L : Set E) ∩ ((m + 1 : ℕ) : ℝ) • B := by
        intro z hz
        rw [Finset.mem_coe, Finset.mem_image] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨hyFin, hidx⟩ := Finset.mem_filter.1 hy
        have hyP : P y := (Finset.mem_filter.1 hyFin).2
        have hfind : Nat.find hyP = m := by simpa [idx, hyP] using hidx
        exact ⟨y.2, hfind ▸ Nat.find_spec hyP⟩
      have hfin_m := hfin (m + 1) (Nat.succ_pos m)
      calc Fm.card
          = ((Fm.image (Subtype.val : L → E) : Finset E) : Set E).ncard := by
            rw [Set.ncard_coe_finset, Finset.card_image_of_injective Fm Subtype.val_injective]
        _ ≤ ((L : Set E) ∩ ((m + 1 : ℕ) : ℝ) • B).ncard := Set.ncard_le_ncard himg_sub hfin_m
        _ ≤ (2 * (m + 1)) ^ finrank ℝ E * ((L : Set E) ∩ B).ncard :=
            ncard_inter_succ_smul_le L hBc hBs m hfin_m
    have hcard_real : (Fm.card : ℝ) ≤
        ((2 * (m + 1) : ℝ) ^ finrank ℝ E) * (((L : Set E) ∩ B).ncard : ℝ) := by
      have hcast : (((2 * (m + 1)) ^ finrank ℝ E * ((L : Set E) ∩ B).ncard : ℕ) : ℝ) =
          ((2 * (m + 1) : ℝ) ^ finrank ℝ E) * (((L : Set E) ∩ B).ncard : ℝ) := by
        push_cast
        ring
      exact hcast ▸ (by exact_mod_cast hcard_m)
    calc ∑ x ∈ Fm, w x
        ≤ ∑ _x ∈ Fm, Real.exp (-Real.pi * (m : ℝ) ^ 2) := Finset.sum_le_sum hw_m
      _ = (Fm.card : ℝ) * Real.exp (-Real.pi * (m : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * (m + 1) : ℝ) ^ finrank ℝ E) * (((L : Set E) ∩ B).ncard : ℝ)) *
            Real.exp (-Real.pi * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_real (Real.exp_pos _).le
      _ = gsShellTerm (finrank ℝ E) m * (((L : Set E) ∩ B).ncard : ℝ) := by
          unfold gsShellTerm
          ring
  calc ∑ m ∈ Finset.range M, ∑ x ∈ Fin.filter (fun x ↦ idx x = m), w x
      ≤ ∑ m ∈ Finset.range M, gsShellTerm (finrank ℝ E) m * (((L : Set E) ∩ B).ncard : ℝ) :=
        Finset.sum_le_sum hfiber
    _ = (∑ m ∈ Finset.range M, gsShellTerm (finrank ℝ E) m) * (((L : Set E) ∩ B).ncard : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ gsShellConst (finrank ℝ E) * (((L : Set E) ∩ B).ncard : ℝ) :=
        mul_le_mul_of_nonneg_right
          ((summable_gsShellTerm _).sum_le_tsum _ fun m _ ↦ gsShellTerm_nonneg _ m)
          (Nat.cast_nonneg _)

/-- **Unconditional summability from Gillet–Soulé shell decay**. -/
theorem gsShell_summable_of_decay (L : Submodule ℤ E) [DiscreteTopology L]
    {B : Set E} (hBc : Convex ℝ B) (hBs : ∀ x ∈ B, -x ∈ B)
    (hfin : ∀ m : ℕ, 1 ≤ m → ((L : Set E) ∩ (m : ℝ) • B).Finite)
    {w : E → ℝ} (hw_nonneg : ∀ x ∈ L, 0 ≤ w x) (hw_le_one : ∀ x ∈ L, w x ≤ 1)
    (hw_decay : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ L,
      x ∉ (m : ℝ) • B → w x ≤ Real.exp (-Real.pi * (m : ℝ) ^ 2)) :
    Summable (fun x : L ↦ w x) :=
  summable_of_sum_le (fun x : L ↦ hw_nonneg x.1 x.2)
    (gsShell_finset_sum_le_mul_ncard L hBc hBs hfin hw_nonneg hw_le_one hw_decay)

/-- **Gillet–Soulé Abstract Shell-Comparison Theorem** (Gillet–Soulé 1991, Lemma 2):
`∑' x : L, w x ≤ gsShellConst (finrank ℝ E) * ((L ∩ B).ncard : ℝ)`. -/
theorem tsum_le_gsShellConst_mul_ncard (L : Submodule ℤ E) [DiscreteTopology L]
    {B : Set E} (hBc : Convex ℝ B) (hBs : ∀ x ∈ B, -x ∈ B)
    (hfin : ∀ m : ℕ, 1 ≤ m → ((L : Set E) ∩ (m : ℝ) • B).Finite)
    {w : E → ℝ} (hw_nonneg : ∀ x ∈ L, 0 ≤ w x) (hw_le_one : ∀ x ∈ L, w x ≤ 1)
    (hw_decay : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ L,
      x ∉ (m : ℝ) • B → w x ≤ Real.exp (-Real.pi * (m : ℝ) ^ 2)) :
    ∑' x : L, w x ≤ gsShellConst (finrank ℝ E) * (((L : Set E) ∩ B).ncard : ℝ) :=
  Real.tsum_le_of_sum_le (fun x : L ↦ hw_nonneg x.1 x.2)
    (gsShell_finset_sum_le_mul_ncard L hBc hBs hfin hw_nonneg hw_le_one hw_decay)

/-- **Bounded-set specialization of Gillet–Soulé shell comparison**. -/
theorem gsShell_tsum_le_of_isBounded (L : Submodule ℤ E) [DiscreteTopology L]
    {B : Set E} (hBc : Convex ℝ B) (hBs : ∀ x ∈ B, -x ∈ B) (hBb : Bornology.IsBounded B)
    {w : E → ℝ} (hw_nonneg : ∀ x ∈ L, 0 ≤ w x) (hw_le_one : ∀ x ∈ L, w x ≤ 1)
    (hw_decay : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ L,
      x ∉ (m : ℝ) • B → w x ≤ Real.exp (-Real.pi * (m : ℝ) ^ 2)) :
    ∑' x : L, w x ≤ gsShellConst (finrank ℝ E) * (((L : Set E) ∩ B).ncard : ℝ) := by
  refine tsum_le_gsShellConst_mul_ncard L hBc hBs (fun m _ ↦ ?_) hw_nonneg hw_le_one hw_decay
  rw [Set.inter_comm]
  exact AddSubgroup.finite_inter L.toAddSubgroup (hBb.smul₀ (m : ℝ))

/-- **Logarithmic Gillet–Soulé upper bound**: when `B.Nonempty` and `0 < w 0`,
`log (∑' x : L, w x) ≤ gsShellLogOffset (finrank ℝ E) + log ((L ∩ B).ncard)`. -/
theorem gsShell_log_tsum_le_add_log_ncard (L : Submodule ℤ E) [DiscreteTopology L]
    {B : Set E} (hBc : Convex ℝ B) (hBs : ∀ x ∈ B, -x ∈ B) (hBne : B.Nonempty)
    (hfin : ∀ m : ℕ, 1 ≤ m → ((L : Set E) ∩ (m : ℝ) • B).Finite)
    {w : E → ℝ} (hw0 : 0 < w 0) (hw_nonneg : ∀ x ∈ L, 0 ≤ w x) (hw_le_one : ∀ x ∈ L, w x ≤ 1)
    (hw_decay : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ L,
      x ∉ (m : ℝ) • B → w x ≤ Real.exp (-Real.pi * (m : ℝ) ^ 2)) :
    Real.log (∑' x : L, w x) ≤
      gsShellLogOffset (finrank ℝ E) + Real.log (((L : Set E) ∩ B).ncard) := by
  have hsum := gsShell_summable_of_decay L hBc hBs hfin hw_nonneg hw_le_one hw_decay
  have hw0_le : w 0 ≤ ∑' x : L, w x := by
    simpa using hsum.sum_le_tsum ({(0 : L)} : Finset L) (fun x _ ↦ hw_nonneg x.1 x.2)
  have hfin1 : ((L : Set E) ∩ B).Finite := by simpa using hfin 1 le_rfl
  have hncard_pos : 0 < (((L : Set E) ∩ B).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hfin1).2
      ⟨0, L.zero_mem, zero_mem_of_convex_symm_nonempty hBc hBs hBne⟩
  calc Real.log (∑' x : L, w x)
      ≤ Real.log (gsShellConst (finrank ℝ E) * (((L : Set E) ∩ B).ncard : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le hw0 hw0_le)
          (tsum_le_gsShellConst_mul_ncard L hBc hBs hfin hw_nonneg hw_le_one hw_decay)
    _ = gsShellLogOffset (finrank ℝ E) + Real.log (((L : Set E) ∩ B).ncard) :=
        Real.log_mul (gsShellConst_pos _).ne' hncard_pos.ne'

end NormedComparison

end ShellComparison

section ClosedBallAndBox

private lemma smul_closedBall_zero {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℝ} (hc : 0 < c) (R : ℝ) :
    c • Metric.closedBall (0 : V) R = Metric.closedBall (0 : V) (c * R) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_le_iff₀ hc]

private lemma neg_mem_closedBall_zero {V : Type*} [SeminormedAddCommGroup V] {R : ℝ} {x : V}
    (hx : x ∈ Metric.closedBall (0 : V) R) : -x ∈ Metric.closedBall (0 : V) R := by
  simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hx

private lemma closedBall_exp_le_one (R x : ℝ) : Real.exp (-Real.pi * (x / R) ^ 2) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, sq_nonneg (x / R)])

private lemma closedBall_exp_decay {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 1 ≤ m) {x : V}
    (hx_not : x ∉ (m : ℝ) • Metric.closedBall (0 : V) R) :
    Real.exp (-Real.pi * (‖x‖ / R) ^ 2) ≤ Real.exp (-Real.pi * (m : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [smul_closedBall_zero hm_pos R, Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
  have hsq : (m : ℝ) ^ 2 ≤ (‖x‖ / R) ^ 2 :=
    pow_le_pow_left₀ hm_pos.le ((lt_div_iff₀ hR).2 hx_not).le 2
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

section NormedBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unconditional Gaussian summability at arbitrary scale `R > 0`** on any discrete `ℤ`-submodule
of a finite-dimensional real normed space `E`. -/
theorem gsShell_summable_exp_neg_pi_div_sq (L : Submodule ℤ E) [DiscreteTopology L]
    {R : ℝ} (hR : 0 < R) :
    Summable (fun x : L ↦ Real.exp (-Real.pi * (‖x‖ / R) ^ 2)) := by
  have hfin : ∀ m : ℕ, 1 ≤ m → ((L : Set E) ∩ (m : ℝ) • Metric.closedBall (0 : E) R).Finite := by
    intro m _
    rw [Set.inter_comm]
    exact AddSubgroup.finite_inter L.toAddSubgroup (Metric.isBounded_closedBall.smul₀ (m : ℝ))
  have hsub := gsShell_summable_of_decay L (convex_closedBall 0 R)
    (fun _ hx ↦ neg_mem_closedBall_zero hx) hfin (fun _ _ ↦ (Real.exp_pos _).le)
    (fun x _ ↦ closedBall_exp_le_one R ‖x‖) (fun _ hm _ _ hx ↦ closedBall_exp_decay hR hm hx)
  simpa only [Submodule.norm_coe] using hsub

/-- **Unconditional unit-scale Gaussian summability** on `L ⊆ E`. -/
theorem gsShell_summable_exp_neg_pi_norm_sq (L : Submodule ℤ E) [DiscreteTopology L] :
    Summable (fun x : L ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
  simpa only [div_one] using gsShell_summable_exp_neg_pi_div_sq L zero_lt_one

/-- The zero lattice vector contributes `1` to `∑' x : L, exp(-π ‖x‖^2)`. -/
theorem gsShell_one_le_tsum_exp_neg_pi_norm_sq (L : Submodule ℤ E) [DiscreteTopology L] :
    1 ≤ ∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  simpa using (gsShell_summable_exp_neg_pi_norm_sq L).sum_le_tsum ({(0 : L)} : Finset L)
    (fun _ _ ↦ (Real.exp_pos _).le)

/-- **Lower bound of Gillet–Soulé closed-ball comparison at radius `R > 0`**. -/
theorem gsShell_exp_neg_pi_mul_ncard_closedBall_radius_le_tsum (L : Submodule ℤ E)
    [DiscreteTopology L] (R : ℝ) (hR : 0 < R) :
    Real.exp (-Real.pi) * (((L : Set E) ∩ Metric.closedBall 0 R).ncard : ℝ) ≤
      ∑' x : L, Real.exp (-Real.pi * (‖x‖ / R) ^ 2) := by
  classical
  have hfinE : ((L : Set E) ∩ Metric.closedBall (0 : E) R).Finite := by
    rw [Set.inter_comm]
    exact AddSubgroup.finite_inter L.toAddSubgroup Metric.isBounded_closedBall
  let SL : Set L := {x : L | (x : E) ∈ Metric.closedBall (0 : E) R}
  have himg : (Subtype.val : L → E) '' SL = (L : Set E) ∩ Metric.closedBall (0 : E) R := by
    ext y
    simp only [SL, Set.mem_image, Set.mem_ofPred, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨hxy ▸ x.2, hxy ▸ hx⟩, fun ⟨hyL, hyB⟩ ↦ ⟨⟨y, hyL⟩, hyB, rfl⟩⟩
  have hfinL : SL.Finite :=
    Set.Finite.of_finite_image (himg.symm ▸ hfinE) Subtype.val_injective.injOn
  have hcard_eq : (hfinL.toFinset.card : ℝ) =
      (((L : Set E) ∩ Metric.closedBall (0 : E) R).ncard : ℝ) := by
    rw [← Set.ncard_eq_toFinset_card _ hfinL, ← himg, Subtype.val_injective.injOn.ncard_image]
  have hterm : ∀ x ∈ hfinL.toFinset,
      Real.exp (-Real.pi) ≤ Real.exp (-Real.pi * (‖x‖ / R) ^ 2) := by
    intro x hx
    have hxB : (x : E) ∈ Metric.closedBall (0 : E) R := hfinL.mem_toFinset.1 hx
    rw [Metric.mem_closedBall, dist_zero_right] at hxB
    have hdiv1 : ‖x‖ / R ≤ 1 := Submodule.norm_coe x ▸ (div_le_one hR).2 hxB
    have hsq1 : (‖x‖ / R) ^ 2 ≤ 1 := by nlinarith [show 0 ≤ ‖x‖ / R by positivity]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  rw [← hcard_eq]
  calc Real.exp (-Real.pi) * (hfinL.toFinset.card : ℝ)
      = ∑ _x ∈ hfinL.toFinset, Real.exp (-Real.pi) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ hfinL.toFinset, Real.exp (-Real.pi * (‖x‖ / R) ^ 2) := Finset.sum_le_sum hterm
    _ ≤ ∑' x : L, Real.exp (-Real.pi * (‖x‖ / R) ^ 2) :=
        (gsShell_summable_exp_neg_pi_div_sq L hR).sum_le_tsum hfinL.toFinset
          (fun _ _ ↦ (Real.exp_pos _).le)

/-- **Upper bound of Gillet–Soulé closed-ball comparison at radius `R > 0`**. -/
theorem gsShell_tsum_exp_neg_pi_div_sq_le_mul_ncard_closedBall (L : Submodule ℤ E)
    [DiscreteTopology L] (R : ℝ) (hR : 0 < R) :
    ∑' x : L, Real.exp (-Real.pi * (‖x‖ / R) ^ 2) ≤
      gsShellConst (finrank ℝ E) * (((L : Set E) ∩ Metric.closedBall 0 R).ncard : ℝ) := by
  have hbound := gsShell_tsum_le_of_isBounded L (convex_closedBall (0 : E) R)
    (fun _ hx ↦ neg_mem_closedBall_zero hx) Metric.isBounded_closedBall
    (fun _ _ ↦ (Real.exp_pos _).le) (fun x _ ↦ closedBall_exp_le_one R ‖x‖)
    (fun _ hm _ _ hx ↦ closedBall_exp_decay hR hm hx)
  simpa only [Submodule.norm_coe] using hbound

/-- **Uniform radius-`R` Gillet–Soulé logarithmic theta sandwich** (Gillet–Soulé 1991, Lemma 2). -/
theorem gsShell_abs_log_tsum_div_sq_sub_log_ncard_closedBall_le (L : Submodule ℤ E)
    [DiscreteTopology L] (R : ℝ) (hR : 0 < R) :
    |Real.log (∑' x : L, Real.exp (-Real.pi * (‖x‖ / R) ^ 2)) -
        Real.log (((L : Set E) ∩ Metric.closedBall 0 R).ncard)| ≤
      max Real.pi (gsShellLogOffset (finrank ℝ E)) := by
  have hfinE : ((L : Set E) ∩ Metric.closedBall (0 : E) R).Finite := by
    rw [Set.inter_comm]
    exact AddSubgroup.finite_inter L.toAddSubgroup Metric.isBounded_closedBall
  have hN_pos : 0 < (((L : Set E) ∩ Metric.closedBall (0 : E) R).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hfinE).2 ⟨0, L.zero_mem, Metric.mem_closedBall_self hR.le⟩
  have hlo := gsShell_exp_neg_pi_mul_ncard_closedBall_radius_le_tsum L R hR
  have hhi := gsShell_tsum_exp_neg_pi_div_sq_le_mul_ncard_closedBall L R hR
  have hprod_pos : 0 < Real.exp (-Real.pi) *
      (((L : Set E) ∩ Metric.closedBall (0 : E) R).ncard : ℝ) := by positivity
  have h1 := Real.log_le_log hprod_pos hlo
  rw [Real.log_mul (Real.exp_pos _).ne' hN_pos.ne', Real.log_exp] at h1
  have h2 := Real.log_le_log (lt_of_lt_of_le hprod_pos hlo) hhi
  rw [Real.log_mul (gsShellConst_pos _).ne' hN_pos.ne'] at h2
  have hhi_log : Real.log (∑' x : L, Real.exp (-Real.pi * (‖x‖ / R) ^ 2)) -
      Real.log (((L : Set E) ∩ Metric.closedBall 0 R).ncard) ≤
        gsShellLogOffset (finrank ℝ E) := by
    unfold gsShellLogOffset
    linarith
  exact abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans (by linarith),
    hhi_log.trans (le_max_right _ _)⟩

/-- **Unit closed-ball lower bound**. -/
theorem gsShell_exp_neg_pi_mul_ncard_closedBall_le_tsum (L : Submodule ℤ E) [DiscreteTopology L] :
    Real.exp (-Real.pi) * (((L : Set E) ∩ Metric.closedBall 0 1).ncard : ℝ) ≤
      ∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  simpa only [div_one] using
    gsShell_exp_neg_pi_mul_ncard_closedBall_radius_le_tsum L 1 zero_lt_one

/-- **Unit closed-ball Gillet–Soulé upper bound**. -/
theorem gsShell_tsum_exp_neg_pi_norm_sq_le_mul_ncard_closedBall (L : Submodule ℤ E)
    [DiscreteTopology L] :
    ∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2) ≤
      gsShellConst (finrank ℝ E) * (((L : Set E) ∩ Metric.closedBall 0 1).ncard : ℝ) := by
  simpa only [div_one] using
    gsShell_tsum_exp_neg_pi_div_sq_le_mul_ncard_closedBall L 1 zero_lt_one

/-- **Unit closed-ball logarithmic theta sandwich** (Gillet–Soulé 1991, Lemma 2 & Theorem 1). -/
theorem gsShell_abs_log_tsum_sub_log_ncard_closedBall_le (L : Submodule ℤ E) [DiscreteTopology L] :
    |Real.log (∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2)) -
        Real.log (((L : Set E) ∩ Metric.closedBall 0 1).ncard)| ≤
      max Real.pi (gsShellLogOffset (finrank ℝ E)) := by
  simpa only [div_one] using
    gsShell_abs_log_tsum_div_sq_sub_log_ncard_closedBall_le L 1 zero_lt_one

end NormedBall

private lemma closedBall_pi_eq_Icc (ι : Type*) [Fintype ι] :
    Metric.closedBall (0 : ι → ℝ) 1 = Set.pi Set.univ fun _ : ι ↦ Set.Icc (-1 : ℝ) 1 := by
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
    Real.norm_eq_abs, abs_le, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]

/-- **Sup-norm coordinate box `[-1, 1]^ι` lower bound** on `ι → ℝ`. -/
theorem gsShell_exp_neg_pi_mul_ncard_pi_Icc_le_tsum {ι : Type*} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] :
    Real.exp (-Real.pi) *
        (((L : Set (ι → ℝ)) ∩ Set.pi Set.univ fun _ : ι ↦ Set.Icc (-1 : ℝ) 1).ncard : ℝ) ≤
      ∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  rw [← closedBall_pi_eq_Icc ι]
  exact gsShell_exp_neg_pi_mul_ncard_closedBall_le_tsum L

/-- **Sup-norm coordinate box `[-1, 1]^ι` Gillet–Soulé upper bound** on `ι → ℝ`. -/
theorem gsShell_tsum_exp_neg_pi_norm_sq_le_mul_ncard_pi_Icc {ι : Type*} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] :
    ∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2) ≤
      gsShellConst (Fintype.card ι) *
        (((L : Set (ι → ℝ)) ∩ Set.pi Set.univ fun _ : ι ↦ Set.Icc (-1 : ℝ) 1).ncard : ℝ) := by
  rw [← closedBall_pi_eq_Icc ι, ← Module.finrank_fintype_fun_eq_card ℝ]
  exact gsShell_tsum_exp_neg_pi_norm_sq_le_mul_ncard_closedBall L

/-- **Sup-norm coordinate box `[-1, 1]^ι` logarithmic theta sandwich** on `ι → ℝ`. -/
theorem gsShell_abs_log_tsum_sub_log_ncard_pi_Icc_le {ι : Type*} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] :
    |Real.log (∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2)) -
        Real.log (((L : Set (ι → ℝ)) ∩
          Set.pi Set.univ fun _ : ι ↦ Set.Icc (-1 : ℝ) 1).ncard)| ≤
      max Real.pi (gsShellLogOffset (Fintype.card ι)) := by
  rw [← closedBall_pi_eq_Icc ι, ← Module.finrank_fintype_fun_eq_card ℝ]
  exact gsShell_abs_log_tsum_sub_log_ncard_closedBall_le L

end ClosedBallAndBox

section WitnessesAndSharpness

private lemma discreteTopology_span_singleton_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    DiscreteTopology (Submodule.span ℤ ({c} : Set ℝ)) := by
  let b : Basis Unit ℝ ℝ := (Basis.singleton Unit ℝ).unitsSMul (fun _ ↦ Units.mk0 c hc)
  have hrange : Set.range b = ({c} : Set ℝ) := by
    ext x
    simp only [Set.mem_range, Unique.exists_iff, Set.mem_singleton_iff, b,
      Basis.unitsSMul_apply, Basis.singleton_apply, Units.smul_def, Units.val_mk0, smul_eq_mul,
      mul_one]
    exact eq_comm
  rw [← hrange]
  infer_instance

private lemma mem_span_singleton_one_iff (x : ℝ) :
    x ∈ Submodule.span ℤ ({(1 : ℝ)} : Set ℝ) ↔ ∃ k : ℤ, (k : ℝ) = x := by
  rw [Submodule.mem_span_singleton]
  simp only [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, mul_one]

private lemma span_one_inter_sub_Ioo_zero_one_empty {S : Set ℝ}
    (hS : ∀ x ∈ S, 0 < x ∧ x < 1) :
    ((Submodule.span ℤ ({(1 : ℝ)} : Set ℝ) : Set ℝ) ∩ S) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hxL, hxS⟩
  obtain ⟨k, rfl⟩ := (mem_span_singleton_one_iff x).1 hxL
  obtain ⟨h0, h1⟩ := hS _ hxS
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- **One-dimensional concrete lattice count**: `ℤ ∩ [-1, 1] = {-1, 0, 1}` has cardinality `3`. -/
theorem gsShell_ncard_span_one_inter_closedBall :
    ((Submodule.span ℤ ({(1 : ℝ)} : Set ℝ) : Set ℝ) ∩ Metric.closedBall 0 1).ncard = 3 := by
  have hinter : (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ) : Set ℝ) ∩ Metric.closedBall 0 1 =
      ({(-1 : ℝ), 0, 1} : Set ℝ) := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_span_singleton_one_iff,
      Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨k, rfl⟩, hlo, hhi⟩
      have hk_lo : (-1 : ℤ) ≤ k := by exact_mod_cast hlo
      have hk_hi : k ≤ (1 : ℤ) := by exact_mod_cast hhi
      have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact Or.inl (by norm_num)
      · exact Or.inr (Or.inl (by norm_num))
      · exact Or.inr (Or.inr (by norm_num))
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨-1, by norm_num⟩, by norm_num, by norm_num⟩
      · exact ⟨⟨0, by norm_num⟩, by norm_num, by norm_num⟩
      · exact ⟨⟨1, by norm_num⟩, by norm_num, by norm_num⟩
  rw [hinter, Set.ncard_insert_of_notMem (by norm_num),
    Set.ncard_insert_of_notMem (by norm_num), Set.ncard_singleton]

/-- **Concrete two-sided theta sandwich on `ℤ ⊆ ℝ`**. -/
theorem gsShell_span_one_tsum_bounds :
    3 * Real.exp (-Real.pi) ≤
      ∑' x : Submodule.span ℤ ({(1 : ℝ)} : Set ℝ), Real.exp (-Real.pi * ‖x‖ ^ 2) ∧
    (∑' x : Submodule.span ℤ ({(1 : ℝ)} : Set ℝ), Real.exp (-Real.pi * ‖x‖ ^ 2)) ≤
      3 * gsShellConst 1 := by
  let L1 : Submodule ℤ ℝ := Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)
  have _ : DiscreteTopology L1 := discreteTopology_span_singleton_of_ne_zero one_ne_zero
  have hlo := gsShell_exp_neg_pi_mul_ncard_closedBall_le_tsum L1
  have hhi := gsShell_tsum_exp_neg_pi_norm_sq_le_mul_ncard_closedBall L1
  rw [gsShell_ncard_span_one_inter_closedBall, Nat.cast_ofNat] at hlo hhi
  rw [Module.finrank_self] at hhi
  exact ⟨by linarith, by linarith⟩

/-- **Concrete logarithmic theta sandwich on `ℤ ⊆ ℝ`**. -/
theorem gsShell_span_one_abs_log_tsum_sub_log_three_le :
    |Real.log (∑' x : Submodule.span ℤ ({(1 : ℝ)} : Set ℝ), Real.exp (-Real.pi * ‖x‖ ^ 2)) -
        Real.log 3| ≤ max Real.pi (gsShellLogOffset 1) := by
  let L1 : Submodule ℤ ℝ := Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)
  have _ : DiscreteTopology L1 := discreteTopology_span_singleton_of_ne_zero one_ne_zero
  have h := gsShell_abs_log_tsum_sub_log_ncard_closedBall_le L1
  rwa [gsShell_ncard_span_one_inter_closedBall, Nat.cast_ofNat, Module.finrank_self] at h

/-- **Sharpness counterexample (necessity of origin-symmetry under full shell decay)** on
`L = Submodule.span ℤ {(1 : ℝ)} ⊆ ℝ` using `B = (0, 1/2)` and `w = exp(-4π) 1_{1}`. -/
theorem gsShell_exists_counterexample_without_symm :
    let L : Submodule ℤ ℝ := Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)
    ∃ (B : Set ℝ) (w : ℝ → ℝ), Convex ℝ B ∧ B.Nonempty ∧ Bornology.IsBounded B ∧
      (∀ m : ℕ, 1 ≤ m → ((L : Set ℝ) ∩ (m : ℝ) • B).Finite) ∧
      (∀ x ∈ L, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ x ∈ L,
        x ∉ (m : ℝ) • B → w x ≤ Real.exp (-Real.pi * (m : ℝ) ^ 2)) ∧
      ¬ (∑' x : L, w x ≤ gsShellConst (finrank ℝ ℝ) * (((L : Set ℝ) ∩ B).ncard : ℝ)) := by
  classical
  dsimp only
  let L : Submodule ℤ ℝ := Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)
  have _ : DiscreteTopology L := discreteTopology_span_singleton_of_ne_zero one_ne_zero
  let B : Set ℝ := Set.Ioo (0 : ℝ) (1 / 2 : ℝ)
  let w : ℝ → ℝ := fun x ↦ if x = 1 then Real.exp (-4 * Real.pi) else 0
  have hinter : (L : Set ℝ) ∩ B = ∅ :=
    span_one_inter_sub_Ioo_zero_one_empty fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hfin : ∀ m : ℕ, 1 ≤ m → ((L : Set ℝ) ∩ (m : ℝ) • B).Finite := fun m _ ↦ by
    rw [Set.inter_comm]
    exact AddSubgroup.finite_inter L.toAddSubgroup ((Metric.isBounded_Ioo _ _).smul₀ (m : ℝ))
  have hw_bounds : ∀ x ∈ L, 0 ≤ w x ∧ w x ≤ 1 := fun x _ ↦ by
    dsimp only [w]
    split_ifs
    · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [Real.pi_pos])⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hw_decay : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ L,
      x ∉ (m : ℝ) • B → w x ≤ Real.exp (-Real.pi * (m : ℝ) ^ 2) := by
    intro m hm x _ hx_not
    dsimp only [w]
    split_ifs with hx1
    · subst hx1
      have hm2 : m ≤ 2 := by
        by_contra hm_gt
        have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hmemB : (1 : ℝ) / (m : ℝ) ∈ B := ⟨by positivity, (div_lt_iff₀ hm_pos).2 (by linarith)⟩
        exact hx_not ⟨1 / (m : ℝ), hmemB, by
          dsimp only
          rw [smul_eq_mul, mul_one_div_cancel hm_pos.ne']⟩
      have hm_le : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
      have hmsq : (m : ℝ) ^ 2 ≤ 4 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    · exact (Real.exp_pos _).le
  let x₁ : L := ⟨1, (mem_span_singleton_one_iff 1).2 ⟨1, by norm_num⟩⟩
  have htsum : (∑' x : L, w x) = Real.exp (-4 * Real.pi) := by
    rw [tsum_eq_single x₁]
    · simp [w, x₁]
    · intro y hy
      have hy1 : (y : ℝ) ≠ 1 := fun hval ↦ hy (Subtype.ext hval)
      simp [w, hy1]
  refine ⟨B, w, convex_Ioo _ _, ⟨1 / 4, by norm_num, by norm_num⟩, Metric.isBounded_Ioo _ _,
    hfin, hw_bounds, hw_decay, ?_⟩
  rw [hinter, Set.ncard_empty, Nat.cast_zero, mul_zero, htsum, not_le]
  exact Real.exp_pos _

/-- **Sharpness counterexample for the Gaussian weight on the shifted interval `[2/5, 3/5]`**. -/
theorem gsShell_not_le_shifted_Icc_span_one :
    let L : Submodule ℤ ℝ := Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)
    let B : Set ℝ := Set.Icc (2 / 5 : ℝ) (3 / 5 : ℝ)
    Convex ℝ B ∧ ((L : Set ℝ) ∩ B) = ∅ ∧
    ¬ ((∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2)) ≤
        gsShellConst (finrank ℝ ℝ) * (((L : Set ℝ) ∩ B).ncard : ℝ)) := by
  dsimp only
  let L : Submodule ℤ ℝ := Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)
  have _ : DiscreteTopology L := discreteTopology_span_singleton_of_ne_zero one_ne_zero
  have hinter : (L : Set ℝ) ∩ Set.Icc (2 / 5 : ℝ) (3 / 5 : ℝ) = ∅ :=
    span_one_inter_sub_Ioo_zero_one_empty fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨convex_Icc _ _, hinter, ?_⟩
  rw [hinter, Set.ncard_empty, Nat.cast_zero, mul_zero, not_le]
  exact lt_of_lt_of_le zero_lt_one (gsShell_one_le_tsum_exp_neg_pi_norm_sq L)

/-- **Sharpness counterexample (necessity of shell decay for `B = {0}`)** on `(1/40)ℤ ⊆ ℝ`. -/
theorem gsShell_not_le_singleton_zero_scaled_span :
    let L : Submodule ℤ ℝ := Submodule.span ℤ ({(1 / 40 : ℝ)} : Set ℝ)
    let B : Set ℝ := {(0 : ℝ)}
    Convex ℝ B ∧ (∀ x ∈ B, -x ∈ B) ∧ ((L : Set ℝ) ∩ B).ncard = 1 ∧
    ¬ ((∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2)) ≤
        gsShellConst (finrank ℝ ℝ) * (((L : Set ℝ) ∩ B).ncard : ℝ)) := by
  classical
  dsimp only
  let L : Submodule ℤ ℝ := Submodule.span ℤ ({(1 / 40 : ℝ)} : Set ℝ)
  have _ : DiscreteTopology L :=
    discreteTopology_span_singleton_of_ne_zero (by norm_num : (1 / 40 : ℝ) ≠ 0)
  have hinter : (L : Set ℝ) ∩ ({(0 : ℝ)} : Set ℝ) = {(0 : ℝ)} :=
    Set.inter_eq_right.2 (Set.singleton_subset_iff.2 L.zero_mem)
  have hncard : ((L : Set ℝ) ∩ ({(0 : ℝ)} : Set ℝ)).ncard = 1 := by
    rw [hinter, Set.ncard_singleton]
  have hC1_le : gsShellConst 1 ≤ 16 / 3 := by
    have hexp_m14 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
      linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
    have hprod : Real.exp (-1 / 4) * Real.exp (1 / 4) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hexp_m14 (Real.exp_pos (1 / 4)).le
    have hconst := gsShellConst_le_two_pow_succ_mul_exp 1
    norm_num at hconst
    linarith
  let emb : ℤ → L := fun k ↦ ⟨(k : ℝ) * (1 / 40 : ℝ), Submodule.mem_span_singleton.2
    ⟨k, by rw [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]⟩⟩
  have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦ by
    have hval : (k₁ : ℝ) * (1 / 40 : ℝ) = (k₂ : ℝ) * (1 / 40 : ℝ) := congrArg Subtype.val h
    exact_mod_cast (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  let S : Finset L := (Finset.Icc (0 : ℤ) 12).image emb
  have hS_card : S.card = 13 := by
    rw [Finset.card_image_of_injective _ hemb_inj, Int.card_Icc]
    omega
  have hterm_ge : ∀ x ∈ S, (1 / 2 : ℝ) ≤ Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hk0, hk12⟩ := Finset.mem_Icc.1 hk
    have hk0_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have hk12_r : (k : ℝ) ≤ 12 := by exact_mod_cast hk12
    have hemb_norm : ‖emb k‖ = (k : ℝ) * (1 / 40 : ℝ) := by
      rw [← Submodule.norm_coe, Real.norm_eq_abs]
      exact abs_of_nonneg (by positivity)
    rw [hemb_norm]
    have hle3 : (k : ℝ) * (1 / 40 : ℝ) ≤ 3 / 10 := by linarith
    have hsq : ((k : ℝ) * (1 / 40 : ℝ)) ^ 2 ≤ 9 / 100 := by
      calc ((k : ℝ) * (1 / 40 : ℝ)) ^ 2
          ≤ (3 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hle3 2
        _ = 9 / 100 := by norm_num
    have hpi_mul : Real.pi * ((k : ℝ) * (1 / 40 : ℝ)) ^ 2 ≤ 4 * (9 / 100) :=
      mul_le_mul Real.pi_lt_four.le hsq (sq_nonneg _) (by norm_num)
    have hexp_ge : -1 / 2 ≤ -Real.pi * ((k : ℝ) * (1 / 40 : ℝ)) ^ 2 := by linarith
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    exact hhalf.trans (Real.exp_le_exp.2 hexp_ge)
  have htsum_ge : (13 / 2 : ℝ) ≤ ∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    calc (13 / 2 : ℝ) = ∑ _x ∈ S, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hS_card]
          norm_num
      _ ≤ ∑ x ∈ S, Real.exp (-Real.pi * ‖x‖ ^ 2) := Finset.sum_le_sum hterm_ge
      _ ≤ ∑' x : L, Real.exp (-Real.pi * ‖x‖ ^ 2) :=
          (gsShell_summable_exp_neg_pi_norm_sq L).sum_le_tsum S (fun _ _ ↦ (Real.exp_pos _).le)
  refine ⟨convex_singleton 0, fun x hx ↦ ?_, hncard, ?_⟩
  · rw [Set.mem_singleton_iff] at hx ⊢
    rw [hx, neg_zero]
  · rw [hncard, Nat.cast_one, mul_one, Module.finrank_self, not_le]
    linarith

end WitnessesAndSharpness

end ZLattice
