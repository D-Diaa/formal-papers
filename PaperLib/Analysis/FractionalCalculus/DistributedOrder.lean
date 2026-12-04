module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.CompletelyMonotone.Power

/-!
# Distributed-Order Caputo Fractional Calculus, Exponential-Sum Modes, and Rational Approximation

Develops the unified Caputo fractional derivative, distributed-order and discrete multi-term
Caputo operators, Yuan–Agrawal half-line Gaussian representations, quadrature-combined fractional
integral kernels with complete monotonicity and signed splittings, exponential-sum fractional
mode ODEs with quantitative convolution error bounds, and Laplace-transform partial-fraction
bridges:

- **Unified Caputo fractional derivative (`MeasureTheory.caputoDerivative`)**: seamlessly bridges
  integer-order iterated derivatives $f^{(n)}$ at $\alpha = n \in \mathbb{N}$ and higher-order
  Caputo derivatives ${}^C D_{a^+}^{\lceil \alpha \rceil, \alpha} f$ on non-integer strata, with
  locality, linearity, constant annihilation, and real/natural power rules.
- **Distributed-order and discrete multi-term operators (`MeasureTheory.distributedOrderCaputo`,
  `MeasureTheory.multiTermCaputo`)**: interval-stratum decomposition over
  $\bigsqcup_{i=1}^\theta (i - 1, i)$ via measure-zero excision of integer nodes, compact-support
  extension to $(0, \infty)$, and Dirac-sum measure representations.
- **Yuan–Agrawal half-line representation (`MeasureTheory.yuanAgrawal_rpow_sub`,
  `MeasureTheory.yuanAgrawal_rpow_sub_sin`)**: exact Gaussian-type improper integral
  representation of the Riemann–Liouville kernel $t^{-\alpha} / \Gamma(1 - \alpha)$ for
  $0 < \alpha < 1$ and $t > 0$.
- **Quadrature-combined fractional kernels (`MeasureTheory.combinedFractionalKernel`)**: local
  integrability on $(0, T)$, Fubini finite-sum interchange with Caputo derivatives, complete
  monotonicity on $(0, \infty)$ for nonnegative weights when $0 < \alpha_k < 1$, and signed
  splitting via $\varphi = \varphi^+ - \varphi^-$.
- **Exponential-sum fractional modes (`MeasureTheory.expMode`)**: local ODE
  $y_j'(t) = -\lambda_j y_j(t) + w_j g(t)$ with $y_j(0) = 0$, Banach-space initial-value
  uniqueness, and quantitative $L^1$-kernel / $L^\infty$-datum convolution error estimates.
- **Laplace transform and partial-fraction bridges
  (`MeasureTheory.integral_Ioi_exp_neg_mul_rpow_neg`,
  `MeasureTheory.integral_Ioi_exp_neg_mul_sum_exp`, `Polynomial.div_prod_X_add_eq_sum_inv`)**:
  half-line Laplace evaluations and Lagrange partial-fraction decompositions over arbitrary fields,
  together with non-vacuity and negative-weight sharpness witnesses.

## Main declarations

- `MeasureTheory.caputoDerivative`, `MeasureTheory.caputoDerivative_def`,
  `MeasureTheory.caputoDerivative_natCast`, `MeasureTheory.caputoDerivative_zero`,
  `MeasureTheory.caputoDerivative_one`, `MeasureTheory.caputoDerivative_of_mem_Ioo`,
  `MeasureTheory.caputoDerivative_const`, `MeasureTheory.caputoDerivative_congr`,
  `MeasureTheory.caputoDerivative_const_smul`, `MeasureTheory.caputoDerivative_add`,
  `MeasureTheory.caputoDerivative_sub_rpow`, `MeasureTheory.caputoDerivative_sub_pow`.
- `MeasureTheory.distributedOrderCaputo`, `MeasureTheory.distributedOrderCaputo_def`,
  `MeasureTheory.distributedOrderCaputo_zero_order`,
  `MeasureTheory.distributedOrderCaputo_zero_fun`,
  `MeasureTheory.distributedOrderCaputo_const_smul`, `MeasureTheory.distributedOrderCaputo_add`,
  `MeasureTheory.distributedOrderCaputo_congr`,
  `MeasureTheory.distributedOrderCaputo_eq_sum_Ioo`,
  `MeasureTheory.distributedOrderCaputo_eq_integral_Ioi`.
- `MeasureTheory.multiTermCaputo`, `MeasureTheory.multiTermCaputo_def`,
  `MeasureTheory.multiTermCaputo_add`, `MeasureTheory.multiTermCaputo_smul`,
  `MeasureTheory.integral_dirac_caputoDerivative`,
  `MeasureTheory.integral_sum_dirac_caputoDerivative`.
- `MeasureTheory.yuanAgrawal_rpow_sub`, `MeasureTheory.yuanAgrawal_rpow_sub_sin`.
- `MeasureTheory.combinedFractionalKernel`, `MeasureTheory.combinedFractionalKernel_def`,
  `MeasureTheory.integrableOn_combinedFractionalKernel_Ioo`,
  `MeasureTheory.sum_caputoDerivOrder_eq_integral_combinedFractionalKernel`,
  `MeasureTheory.isCompletelyMonotoneOnIoi_rlKernel`,
  `MeasureTheory.isCompletelyMonotoneOnIoi_combinedFractionalKernel`,
  `MeasureTheory.combinedFractionalKernel_posPart_sub_negPart`,
  `MeasureTheory.exists_isCompletelyMonotoneOnIoi_sub_combinedFractionalKernel`.
- `MeasureTheory.expMode`, `MeasureTheory.expMode_def`, `MeasureTheory.expMode_zero`,
  `MeasureTheory.expMode_add`, `MeasureTheory.expMode_smul`, `MeasureTheory.expMode_hasDerivAt`,
  `MeasureTheory.expMode_hasDerivWithinAt_zero`, `MeasureTheory.eq_expMode_of_deriv_eq`,
  `MeasureTheory.norm_integral_kernel_sub_sum_expMode_le`.
- `MeasureTheory.integral_Ioi_exp_neg_mul_rpow_neg`,
  `MeasureTheory.integral_Ioi_exp_neg_mul_sum_exp`,
  `Polynomial.div_prod_X_add_eq_sum_inv_explicit`, `Polynomial.div_prod_X_add_eq_sum_inv`,
  `MeasureTheory.exists_distributedOrderCaputo_witness`,
  `MeasureTheory.exists_not_isCompletelyMonotoneOnIoi_rlKernel_neg_weight`.
-/

public section

open Filter Set
open scoped ContDiff Pointwise Topology

namespace MeasureTheory

/-! ### 1. Unified Caputo Fractional Derivative -/

section UnifiedCaputo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unified left-sided Caputo fractional derivative of real order $\alpha \in \mathbb{R}$ anchored
at $a \in \mathbb{R}$, agreeing with `iteratedDeriv n f t` when $\alpha = n \in \mathbb{N}$ and
with `caputoDerivOrder ⌈α⌉₊ α a f t` otherwise. -/
noncomputable def caputoDerivative (α a : ℝ) (f : ℝ → E) (t : ℝ) : E := by
  classical
  exact if α = (⌈α⌉₊ : ℝ) then iteratedDeriv ⌈α⌉₊ f t else caputoDerivOrder ⌈α⌉₊ α a f t

/-- Definitional unfolding of `MeasureTheory.caputoDerivative`. -/
lemma caputoDerivative_def (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoDerivative α a f t = by
      classical
      exact if α = (⌈α⌉₊ : ℝ) then iteratedDeriv ⌈α⌉₊ f t
        else caputoDerivOrder ⌈α⌉₊ α a f t := by
  rw [caputoDerivative]

/-- At natural orders $\alpha = n \in \mathbb{N}$, `caputoDerivative` reduces to `iteratedDeriv n`.
-/
@[simp, grind =] theorem caputoDerivative_natCast (n : ℕ) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoDerivative (n : ℝ) a f t = iteratedDeriv n f t := by
  rw [caputoDerivative, Nat.ceil_natCast]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- At order $\alpha = 0$, `caputoDerivative` evaluates to $f(t)$. -/
@[simp, grind =] theorem caputoDerivative_zero (a : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoDerivative 0 a f t = f t := by
  simpa using caputoDerivative_natCast 0 a f t

/-- At order $\alpha = 1$, `caputoDerivative` reduces to `deriv f t`. -/
@[simp, grind =] theorem caputoDerivative_one (a : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoDerivative 1 a f t = deriv f t := by
  simpa using caputoDerivative_natCast 1 a f t

private lemma nat_ceil_eq_of_mem_Ioo {i : ℕ} (hi : 1 ≤ i) {α : ℝ}
    (hα : α ∈ Set.Ioo ((i : ℝ) - 1) (i : ℝ)) : ⌈α⌉₊ = i :=
  (Nat.ceil_eq_iff (by omega)).mpr ⟨by rw [Nat.cast_sub hi, Nat.cast_one]; exact hα.1, hα.2.le⟩

/-- On each open unit interval $(i - 1, i)$ with $i \ge 1$, `caputoDerivative` agrees with
`caputoDerivOrder i α a f t`. -/
theorem caputoDerivative_of_mem_Ioo {i : ℕ} (hi : 1 ≤ i) {α : ℝ}
    (hα : α ∈ Set.Ioo ((i : ℝ) - 1) (i : ℝ)) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoDerivative α a f t = caputoDerivOrder i α a f t := by
  have hceil : ⌈α⌉₊ = i := nat_ceil_eq_of_mem_Ioo hi hα
  have hne : α ≠ (⌈α⌉₊ : ℝ) := by rw [hceil]; exact hα.2.ne
  rw [caputoDerivative]
  split_ifs with h
  · exact absurd h hne
  · rw [hceil]

/-- Whenever $\alpha \notin \mathbb{N}$ and $t \le a$, `caputoDerivative α a f t = 0`. -/
theorem caputoDerivative_of_le {α a t : ℝ} (hα : α ≠ (⌈α⌉₊ : ℝ)) (h : t ≤ a) (f : ℝ → E) :
    caputoDerivative α a f t = 0 := by
  rw [caputoDerivative]
  split_ifs with h_eq
  · exact absurd h_eq hα
  · exact caputoDerivOrder_of_le h f

/-- For every $\alpha > 0$, the unified Caputo derivative of a constant function vanishes. -/
@[simp] theorem caputoDerivative_const {α : ℝ} (hα : 0 < α) (a : ℝ) (c : E) (t : ℝ) :
    caputoDerivative α a (fun _ ↦ c) t = 0 := by
  have hpos : 1 ≤ ⌈α⌉₊ := Nat.ceil_pos.mpr hα
  rw [caputoDerivative]
  split_ifs
  · rw [iteratedDeriv_const]
    split_ifs with h0
    · exact absurd h0 (by omega)
    · rfl
  · exact caputoDerivOrder_const hpos α a c t

/-- `caputoDerivative α a (0 : ℝ → E) t = 0`. -/
@[simp, grind =] theorem caputoDerivative_zero_fun (α a t : ℝ) :
    caputoDerivative α a (0 : ℝ → E) t = 0 := by
  rw [caputoDerivative]
  split_ifs
  · exact iteratedDeriv_const_zero
  · exact caputoDerivOrder_zero _ α a t

/-- `caputoDerivative` commutes with negation. -/
@[simp, grind =] theorem caputoDerivative_neg (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoDerivative α a (-f) t = -caputoDerivative α a f t := by
  rw [caputoDerivative, caputoDerivative]
  split_ifs
  · exact iteratedDeriv_neg _ f t
  · exact caputoDerivOrder_neg _ α a f t

/-- `caputoDerivative` commutes with real scalar multiplication. -/
@[simp, grind =] theorem caputoDerivative_const_smul (α a c : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoDerivative α a (c • f) t = c • caputoDerivative α a f t := by
  rw [caputoDerivative, caputoDerivative]
  split_ifs
  · exact iteratedDeriv_const_smul_field c f
  · exact caputoDerivOrder_const_smul _ α a c f t

/-- Locality of `caputoDerivative α a f t` on an open interval $(a, b)$ containing $t$. -/
theorem caputoDerivative_congr {α a b t : ℝ} {f g : ℝ → E}
    (ht : t ∈ Set.Ioo a b) (h : Set.EqOn f g (Set.Ioo a b)) :
    caputoDerivative α a f t = caputoDerivative α a g t := by
  rw [caputoDerivative, caputoDerivative]
  split_ifs
  · exact (h.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).iteratedDeriv_eq _
  · exact caputoDerivOrder_congr (h.mono (Ioo_subset_Ioo_right ht.2.le))

/-- Locality of `caputoDerivative α a f t` on $(a, t)$ when $\alpha \in (i - 1, i)$ ($i \ge 1$). -/
theorem caputoDerivative_congr_Ioo {i : ℕ} (hi : 1 ≤ i) {α a t : ℝ}
    (hα : α ∈ Set.Ioo ((i : ℝ) - 1) (i : ℝ)) {f g : ℝ → E}
    (h : Set.EqOn f g (Set.Ioo a t)) :
    caputoDerivative α a f t = caputoDerivative α a g t := by
  rw [caputoDerivative_of_mem_Ioo hi hα, caputoDerivative_of_mem_Ioo hi hα]
  exact caputoDerivOrder_congr h

/-- Additivity of `caputoDerivative` under $C^{\lceil\alpha\rceil}$ regularity and Riemann–Liouville
integrability of the $\lceil\alpha\rceil$-th derivatives. -/
theorem caputoDerivative_add {α a t : ℝ} {f g : ℝ → E}
    (hf_at : ContDiffAt ℝ ⌈α⌉₊ f t) (hg_at : ContDiffAt ℝ ⌈α⌉₊ g t)
    (hf_on : ContDiffOn ℝ ⌈α⌉₊ f (Set.Ioo a t))
    (hg_on : ContDiffOn ℝ ⌈α⌉₊ g (Set.Ioo a t))
    (hf_int : RiemannLiouvilleIntegrable ((⌈α⌉₊ : ℝ) - α) a (iteratedDeriv ⌈α⌉₊ f) t)
    (hg_int : RiemannLiouvilleIntegrable ((⌈α⌉₊ : ℝ) - α) a (iteratedDeriv ⌈α⌉₊ g) t) :
    caputoDerivative α a (f + g) t =
      caputoDerivative α a f t + caputoDerivative α a g t := by
  rw [caputoDerivative, caputoDerivative, caputoDerivative]
  split_ifs
  · exact iteratedDeriv_add hf_at hg_at
  · rw [caputoDerivOrder_def, caputoDerivOrder_def, caputoDerivOrder_def,
      ← riemannLiouvilleIntegral_add hf_int hg_int]
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    exact iteratedDeriv_add (hf_on.contDiffAt (isOpen_Ioo.mem_nhds hs))
      (hg_on.contDiffAt (isOpen_Ioo.mem_nhds hs))

private lemma eqOn_iteratedDeriv_within_Ioo {i : ℕ} {a t : ℝ} {f : ℝ → E} :
    Set.EqOn (iteratedDeriv i f) (iteratedDerivWithin i f (Set.Icc a t)) (Set.Ioo a t) := by
  intro s hs
  have hset : Set.Ioo a t =ᶠ[𝓝 s] Set.Icc a t := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact ⟨fun h ↦ Ioo_subset_Icc_self h, fun _ ↦ hu⟩
  rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo hs, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_congr_set hset, ← iteratedDerivWithin_eq_iteratedFDerivWithin]

/-- Additivity of `caputoDerivative` on $(i - 1, i)$ ($i \ge 1$) for $f, g \in C^i([a, t])$ with
$a < t$. -/
theorem caputoDerivative_add_of_mem_Ioo {i : ℕ} (hi : 1 ≤ i) {α a t : ℝ}
    (hα : α ∈ Set.Ioo ((i : ℝ) - 1) (i : ℝ)) (hat : a < t) {f g : ℝ → E}
    (hf : ContDiffOn ℝ i f (Set.Icc a t)) (hg : ContDiffOn ℝ i g (Set.Icc a t)) :
    caputoDerivative α a (f + g) t =
      caputoDerivative α a f t + caputoDerivative α a g t := by
  rw [caputoDerivative_of_mem_Ioo hi hα, caputoDerivative_of_mem_Ioo hi hα,
    caputoDerivative_of_mem_Ioo hi hα, caputoDerivOrder_def, caputoDerivOrder_def,
    caputoDerivOrder_def]
  have hf_on : ContDiffOn ℝ i f (Set.Ioo a t) := hf.mono Ioo_subset_Icc_self
  have hg_on : ContDiffOn ℝ i g (Set.Ioo a t) := hg.mono Ioo_subset_Icc_self
  have hord : 0 < (i : ℝ) - α := sub_pos.mpr hα.2
  have hf_cont : ContinuousOn (iteratedDerivWithin i f (Set.Icc a t)) (Set.Icc a t) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hat)
  have hg_cont : ContinuousOn (iteratedDerivWithin i g (Set.Icc a t)) (Set.Icc a t) :=
    hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hat)
  have hf_eq : Set.EqOn (iteratedDeriv i f) (iteratedDerivWithin i f (Set.Icc a t))
      (Set.Ioo a t) := eqOn_iteratedDeriv_within_Ioo
  have hg_eq : Set.EqOn (iteratedDeriv i g) (iteratedDerivWithin i g (Set.Icc a t))
      (Set.Ioo a t) := eqOn_iteratedDeriv_within_Ioo
  have hfg_eq : Set.EqOn (iteratedDeriv i (f + g))
      (iteratedDerivWithin i f (Set.Icc a t) + iteratedDerivWithin i g (Set.Icc a t))
      (Set.Ioo a t) := fun s hs ↦ by
    rw [iteratedDeriv_add (hf_on.contDiffAt (isOpen_Ioo.mem_nhds hs))
      (hg_on.contDiffAt (isOpen_Ioo.mem_nhds hs)), Pi.add_apply, hf_eq hs, hg_eq hs]
  rw [riemannLiouvilleIntegral_congr hf_eq, riemannLiouvilleIntegral_congr hg_eq,
    riemannLiouvilleIntegral_congr hfg_eq,
    ← riemannLiouvilleIntegral_add (ContinuousOn.riemannLiouvilleIntegrable hord hf_cont)
      (ContinuousOn.riemannLiouvilleIntegrable hord hg_cont)]

private lemma gamma_add_nat_eq_prod_mul {z : ℝ} (n : ℕ) (hz : ∀ k < n, z + (k : ℝ) ≠ 0) :
    Real.Gamma (z + (n : ℝ)) = (∏ k ∈ Finset.range n, (z + (k : ℝ))) * Real.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (hz n (Nat.lt_succ_self n)),
      ih fun k hk ↦ hz k (Nat.lt_succ_of_lt hk), Finset.prod_range_succ]
    ring

/-- **Real power rule for the unified Caputo fractional derivative**: for $i \ge 1$,
$\alpha \in (i - 1, i)$, $\beta > i - 1$, and $a < t$,
$({}^C D_{a^+}^\alpha (s \mapsto (s - a)^\beta))(t) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - \alpha)} (t - a)^{\beta - \alpha}$. -/
theorem caputoDerivative_sub_rpow {i : ℕ} {α β a t : ℝ}
    (hi : 1 ≤ i) (hα : α ∈ Set.Ioo ((i : ℝ) - 1) (i : ℝ))
    (hβ : (i : ℝ) - 1 < β) (hat : a < t) :
    caputoDerivative α a (fun s : ℝ ↦ (s - a) ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * (t - a) ^ (β - α) := by
  rw [caputoDerivative_of_mem_Ioo hi hα, caputoDerivOrder_def]
  have hcongr : riemannLiouvilleIntegral ((i : ℝ) - α) a
      (iteratedDeriv i fun s : ℝ ↦ (s - a) ^ β) t =
      riemannLiouvilleIntegral ((i : ℝ) - α) a
        (fun s : ℝ ↦ (∏ k ∈ Finset.range i, (β - (k : ℝ))) • (s - a) ^ (β - (i : ℝ))) t := by
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    rw [iteratedDeriv_sub_rpow i β hs.1, smul_eq_mul]
  rw [hcongr]
  change riemannLiouvilleIntegral ((i : ℝ) - α) a
    ((∏ k ∈ Finset.range i, (β - (k : ℝ))) • fun s : ℝ ↦ (s - a) ^ (β - (i : ℝ))) t = _
  rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα.2) (by linarith) hat]
  set z : ℝ := β - (i : ℝ) + 1
  have hGam : Real.Gamma (β + 1) =
      (∏ k ∈ Finset.range i, (β - (k : ℝ))) * Real.Gamma z := by
    have hzn : z + (i : ℝ) = β + 1 := by dsimp [z]; ring
    rw [← hzn, gamma_add_nat_eq_prod_mul i (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])]
    congr 1
    rw [← Finset.prod_range_reflect (fun k ↦ z + (k : ℝ)) i]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)),
      Nat.cast_sub (Nat.one_le_of_lt (Finset.mem_range.mp hk)), Nat.cast_one]
    dsimp [z]
    ring
  rw [show (i : ℝ) - α + (β - (i : ℝ)) + 1 = β + 1 - α by ring,
    show (i : ℝ) - α + (β - (i : ℝ)) = β - α by ring,
    ← mul_assoc, ← mul_div_assoc, ← hGam]

/-- Monomial annihilation below the integer ceiling: for $i \ge 1$, $\alpha \in (i - 1, i)$, and
$k < i$, $({}^C D_{a^+}^\alpha (s \mapsto (s - a)^k))(t) = 0$. -/
theorem caputoDerivative_sub_pow_of_lt {i k : ℕ} (hi : 1 ≤ i) {α : ℝ}
    (hα : α ∈ Set.Ioo ((i : ℝ) - 1) (i : ℝ)) (hk : k < i) (a t : ℝ) :
    caputoDerivative α a (fun s : ℝ ↦ (s - a) ^ k) t = 0 := by
  rw [caputoDerivative_of_mem_Ioo hi hα, caputoDerivOrder_def]
  have hzero : iteratedDeriv i (fun s : ℝ ↦ (s - a) ^ k) = 0 := by
    ext s
    rw [iteratedDeriv_comp_sub_const i (· ^ k) a]
    dsimp only
    rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hk, Nat.cast_zero, zero_mul,
      Pi.zero_apply]
  rw [hzero, riemannLiouvilleIntegral_zero]

/-- Monomial power rule at or above the integer ceiling: for $i \ge 1$, $\alpha \in (i - 1, i)$,
$i \le k$, and $a < t$,
$({}^C D_{a^+}^\alpha (s \mapsto (s - a)^k))(t) =
\frac{k!}{\Gamma(k + 1 - \alpha)} (t - a)^{k - \alpha}$. -/
theorem caputoDerivative_sub_pow_of_le {i k : ℕ} (hi : 1 ≤ i) {α a t : ℝ}
    (hα : α ∈ Set.Ioo ((i : ℝ) - 1) (i : ℝ)) (hk : i ≤ k) (hat : a < t) :
    caputoDerivative α a (fun s : ℝ ↦ (s - a) ^ k) t =
      (k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 1 - α) * (t - a) ^ ((k : ℝ) - α) := by
  rw [caputoDerivative_congr_Ioo hi hα (fun s _ ↦ (Real.rpow_natCast (s - a) k).symm),
    caputoDerivative_sub_rpow hi hα (by exact_mod_cast (by omega : i - 1 < k)) hat,
    Real.Gamma_nat_eq_factorial]

/-- **Unified monomial power rule for the Caputo fractional derivative**: for $i \ge 1$,
$\alpha \in (i - 1, i)$, and $a < t$, $({}^C D_{a^+}^\alpha (s \mapsto (s - a)^k))(t)$ vanishes for
$k < i$ and equals $\frac{k!}{\Gamma(k + 1 - \alpha)} (t - a)^{k - \alpha}$ for $i \le k$. -/
theorem caputoDerivative_sub_pow {i k : ℕ} {α a t : ℝ}
    (hi : 1 ≤ i) (hα : α ∈ Set.Ioo ((i : ℝ) - 1) (i : ℝ)) (hat : a < t) :
    caputoDerivative α a (fun s : ℝ ↦ (s - a) ^ k) t =
      if k < i then 0
      else (k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 1 - α) * (t - a) ^ ((k : ℝ) - α) := by
  split_ifs with hk
  · exact caputoDerivative_sub_pow_of_lt hi hα hk a t
  · exact caputoDerivative_sub_pow_of_le hi hα (by omega) hat

end UnifiedCaputo

/-! ### 2. Distributed-Order and Discrete Multi-Term Caputo Operators -/

section DistributedOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distributed-order left-sided Caputo fractional differential operator
$({}^C D_{a^+}^\varphi f)(t) =
\int_0^\theta \varphi(\alpha) ({}^C D_{a^+}^\alpha f)(t)\,\mathrm{d}\alpha$
with weight function $\varphi : \mathbb{R} \to \mathbb{R}$ and maximum order
$\theta \in \mathbb{N}$. -/
noncomputable def distributedOrderCaputo (φ : ℝ → ℝ) (θ : ℕ) (a : ℝ)
    (f : ℝ → E) (t : ℝ) : E :=
  ∫ α in (0 : ℝ)..(θ : ℝ), φ α • caputoDerivative α a f t

/-- Definitional unfolding of `MeasureTheory.distributedOrderCaputo`. -/
lemma distributedOrderCaputo_def (φ : ℝ → ℝ) (θ : ℕ) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    distributedOrderCaputo φ θ a f t =
      ∫ α in (0 : ℝ)..(θ : ℝ), φ α • caputoDerivative α a f t := by
  rw [distributedOrderCaputo]

/-- At maximum order $\theta = 0$, `distributedOrderCaputo` vanishes. -/
@[simp, grind =] theorem distributedOrderCaputo_zero_order
    (φ : ℝ → ℝ) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    distributedOrderCaputo φ 0 a f t = 0 := by
  simp [distributedOrderCaputo]

/-- `distributedOrderCaputo` maps the zero function to `0`. -/
@[simp, grind =] theorem distributedOrderCaputo_zero_fun (φ : ℝ → ℝ) (θ : ℕ) (a t : ℝ) :
    distributedOrderCaputo φ θ a (0 : ℝ → E) t = 0 := by
  simp [distributedOrderCaputo]

/-- `distributedOrderCaputo` commutes with real scalar multiplication. -/
@[simp, grind =] theorem distributedOrderCaputo_const_smul
    (φ : ℝ → ℝ) (θ : ℕ) (a c : ℝ) (f : ℝ → E) (t : ℝ) :
    distributedOrderCaputo φ θ a (c • f) t = c • distributedOrderCaputo φ θ a f t := by
  rw [distributedOrderCaputo, distributedOrderCaputo, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun α _ ↦ ?_
  rw [caputoDerivative_const_smul, smul_comm]

/-- Additivity of `distributedOrderCaputo` under interval integrability and pointwise additivity on
$(0, \theta)$. -/
theorem distributedOrderCaputo_add {φ : ℝ → ℝ} {θ : ℕ} {a t : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable (fun α ↦ φ α • caputoDerivative α a f t) volume 0 θ)
    (hg : IntervalIntegrable (fun α ↦ φ α • caputoDerivative α a g t) volume 0 θ)
    (hadd : ∀ α ∈ Set.Ioo (0 : ℝ) (θ : ℝ),
      caputoDerivative α a (f + g) t = caputoDerivative α a f t + caputoDerivative α a g t) :
    distributedOrderCaputo φ θ a (f + g) t =
      distributedOrderCaputo φ θ a f t + distributedOrderCaputo φ θ a g t := by
  rw [distributedOrderCaputo, distributedOrderCaputo, distributedOrderCaputo,
    ← intervalIntegral.integral_add hf hg]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ α ∂(volume : Measure ℝ), α ≠ 0 ∧ α ≠ (θ : ℝ) :=
    (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
  filter_upwards [hne] with α ⟨_, hθ⟩ hmem
  rw [uIoc_of_le (Nat.cast_nonneg θ)] at hmem
  rw [hadd α ⟨hmem.1, lt_of_le_of_ne hmem.2 hθ⟩, smul_add]

/-- Locality of `distributedOrderCaputo φ θ a f t` on an open interval $(a, b)$ containing $t$. -/
theorem distributedOrderCaputo_congr {φ : ℝ → ℝ} {θ : ℕ} {a b t : ℝ} {f g : ℝ → E}
    (ht : t ∈ Set.Ioo a b) (h : Set.EqOn f g (Set.Ioo a b)) :
    distributedOrderCaputo φ θ a f t = distributedOrderCaputo φ θ a g t := by
  rw [distributedOrderCaputo, distributedOrderCaputo]
  refine intervalIntegral.integral_congr fun α _ ↦ ?_
  rw [caputoDerivative_congr ht h]

/-- **Stratum decomposition of the distributed-order Caputo operator**: on a real Banach space $E$,
when $\alpha \mapsto \varphi(\alpha) ({}^C D_{a^+}^\alpha f)(t)$ is interval integrable on
$[0, \theta]$, excising the finite set of integer orders $\{0, 1, \dots, \theta\}$ yields
$({}^C D_{a^+}^\varphi f)(t) =
\sum_{i = 1}^\theta \int_{(i - 1, i)} \varphi(\alpha) ({}^C D_{a^+}^{i, \alpha} f)(t)\,
\mathrm{d}\alpha$. -/
theorem distributedOrderCaputo_eq_sum_Ioo
    {φ : ℝ → ℝ} {θ : ℕ} {a : ℝ} {f : ℝ → E} {t : ℝ}
    (hint : IntervalIntegrable (fun α ↦ φ α • caputoDerivative α a f t) volume 0 θ) :
    distributedOrderCaputo φ θ a f t =
      ∑ i ∈ Finset.Icc 1 θ,
        ∫ α in Set.Ioo ((i : ℝ) - 1) (i : ℝ), φ α • caputoDerivOrder i α a f t := by
  let g : ℝ → E := fun α ↦ φ α • caputoDerivative α a f t
  have hadj : ∀ k < θ, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    refine hint.mono_set ?_
    rw [uIcc_of_le (by exact_mod_cast Nat.le_succ k), uIcc_of_le (Nat.cast_nonneg θ)]
    exact Icc_subset_Icc (Nat.cast_nonneg k) (Nat.cast_le.mpr (Nat.succ_le_of_lt hk))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hadj
  simp only [Nat.cast_zero] at hsum
  rw [distributedOrderCaputo, ← hsum]
  have hIcc : Finset.Icc 1 θ = (Finset.range θ).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i - 1, by omega, by omega⟩, fun ⟨k, hk, hik⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIcc, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hsub_eq : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
  rw [Function.Embedding.coeFn_mk, hsub_eq,
    intervalIntegral.integral_of_le (by push_cast; linarith), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
  dsimp only [g]
  rw [caputoDerivative_of_mem_Ioo hk1 (by rwa [hsub_eq])]

/-- Compactly supported distributed-order equivalence on $(0, \infty)$: when $\varphi(\alpha) = 0$
for all $\alpha > \theta$, the half-line integral over $(0, \infty)$ equals
`distributedOrderCaputo φ θ a f t`. -/
theorem distributedOrderCaputo_eq_integral_Ioi
    {φ : ℝ → ℝ} {θ : ℕ} {a : ℝ} {f : ℝ → E} {t : ℝ}
    (hsupp : ∀ α, (θ : ℝ) < α → φ α = 0)
    (hint : IntegrableOn (fun α ↦ φ α • caputoDerivative α a f t) (Set.Ioi 0)) :
    (∫ α in Set.Ioi 0, φ α • caputoDerivative α a f t) =
      distributedOrderCaputo φ θ a f t := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (θ : ℝ) ∪ Set.Ioi (θ : ℝ) :=
    (Ioc_union_Ioi_eq_Ioi (Nat.cast_nonneg θ)).symm
  rw [hunion, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg θ)))]
  have hzero : (∫ α in Set.Ioi (θ : ℝ), φ α • caputoDerivative α a f t) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦ ?_
    rw [hsupp α hα, zero_smul]
  rw [hzero, add_zero, distributedOrderCaputo, intervalIntegral.integral_of_le (Nat.cast_nonneg θ)]

/-- Discrete multi-term Caputo fractional differential operator
$\sum_{n = 0}^{N - 1} \beta_n ({}^C D_{a^+}^{\alpha_n} f)(t)$. -/
noncomputable def multiTermCaputo {N : ℕ} (β α : Fin N → ℝ) (a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∑ n : Fin N, β n • caputoDerivative (α n) a f t

/-- Definitional unfolding of `MeasureTheory.multiTermCaputo`. -/
lemma multiTermCaputo_def {N : ℕ} (β α : Fin N → ℝ) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    multiTermCaputo β α a f t = ∑ n : Fin N, β n • caputoDerivative (α n) a f t := by
  rw [multiTermCaputo]

/-- `multiTermCaputo` maps the zero function to `0`. -/
@[simp, grind =] theorem multiTermCaputo_zero_fun {N : ℕ} (β α : Fin N → ℝ) (a t : ℝ) :
    multiTermCaputo β α a (0 : ℝ → E) t = 0 := by
  simp [multiTermCaputo]

/-- `multiTermCaputo` commutes with real scalar multiplication. -/
@[simp, grind =] theorem multiTermCaputo_smul {N : ℕ} (β α : Fin N → ℝ) (a c : ℝ)
    (f : ℝ → E) (t : ℝ) :
    multiTermCaputo β α a (c • f) t = c • multiTermCaputo β α a f t := by
  rw [multiTermCaputo, multiTermCaputo, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [caputoDerivative_const_smul, smul_comm]

/-- Additivity of `multiTermCaputo` under termwise additivity of `caputoDerivative`. -/
theorem multiTermCaputo_add {N : ℕ} {β α : Fin N → ℝ} {a t : ℝ} {f g : ℝ → E}
    (hadd : ∀ n : Fin N,
      caputoDerivative (α n) a (f + g) t =
        caputoDerivative (α n) a f t + caputoDerivative (α n) a g t) :
    multiTermCaputo β α a (f + g) t =
      multiTermCaputo β α a f t + multiTermCaputo β α a g t := by
  simp_rw [multiTermCaputo, hadd, smul_add, Finset.sum_add_distrib]

/-- Dirac-measure integral bridge for `caputoDerivative`. -/
theorem integral_dirac_caputoDerivative [CompleteSpace E] (β α₀ a : ℝ) (f : ℝ → E) (t : ℝ) :
    (∫ x, (β • caputoDerivative x a f t) ∂(Measure.dirac α₀)) =
      β • caputoDerivative α₀ a f t := by
  rw [integral_dirac]

/-- Finite sum of Dirac measures bridge: integrating `caputoDerivative · a f t` against
$\sum_{n = 0}^{N - 1} \beta_n \delta_{\alpha_n}$ ($\beta_n \ge 0$) recovers
`multiTermCaputo β α a f t`. -/
theorem integral_sum_dirac_caputoDerivative [CompleteSpace E] {N : ℕ} {β α : Fin N → ℝ}
    (hβ : ∀ n, 0 ≤ β n) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    (∫ x, caputoDerivative x a f t ∂(∑ n : Fin N, ENNReal.ofReal (β n) • Measure.dirac (α n))) =
      multiTermCaputo β α a f t := by
  rw [integral_finsetSum_measure]
  · rw [multiTermCaputo]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hβ n)]
  · intro n _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

/-- Termwise Dirac-integral representation of `multiTermCaputo` for arbitrary signed weights. -/
theorem sum_integral_dirac_caputoDerivative [CompleteSpace E] {N : ℕ} (β α : Fin N → ℝ) (a : ℝ)
    (f : ℝ → E) (t : ℝ) :
    (∑ n : Fin N, ∫ x, (β n • caputoDerivative x a f t) ∂(Measure.dirac (α n))) =
      multiTermCaputo β α a f t := by
  simp_rw [integral_dirac_caputoDerivative, multiTermCaputo]

end DistributedOrder

/-! ### 3. Yuan–Agrawal Half-Line Integral Representation -/

section YuanAgrawal

/-- Integrability of the Yuan–Agrawal integrand $s \mapsto s^{2\alpha - 1} \mathrm{e}^{-t s^2}$ on
$(0, \infty)$ for $\alpha > 0$ and $t > 0$. -/
theorem integrableOn_yuanAgrawal {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s ^ (2 * α - 1) * Real.exp (-t * s ^ 2)) (Set.Ioi 0) := by
  simpa only [Real.rpow_two] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 2 * α - 1) (b := t)
      (by linarith) two_pos ht

/-- **Yuan–Agrawal half-line integral identity**: for $0 < \alpha < 1$ and $t > 0$,
$\frac{t^{-\alpha}}{\Gamma(1 - \alpha)} = \frac{2}{\Gamma(\alpha)\Gamma(1 - \alpha)}
\int_0^\infty s^{2\alpha - 1} \mathrm{e}^{-t s^2}\,\mathrm{d}s$. -/
theorem yuanAgrawal_rpow_sub {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    t ^ (-α) / Real.Gamma (1 - α) =
      (2 / (Real.Gamma α * Real.Gamma (1 - α))) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * α - 1) * Real.exp (-t * s ^ 2) := by
  have hint : (∫ s in Set.Ioi (0 : ℝ), s ^ (2 * α - 1) * Real.exp (-t * s ^ 2)) =
      t ^ (-α) * (1 / 2) * Real.Gamma α := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * α - 1) (b := t)
      two_pos (by linarith) ht
    simp only [Real.rpow_two] at h
    rw [h, show -(2 * α - 1 + 1) / 2 = -α by ring, show (2 * α - 1 + 1) / 2 = α by ring]
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hG1α : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  rw [hint]
  field_simp [hGα, hG1α]

/-- **Trigonometric Yuan–Agrawal identity**: via Euler's reflection formula
$\Gamma(\alpha)\Gamma(1 - \alpha) = \pi / \sin(\pi\alpha)$, for $0 < \alpha < 1$ and $t > 0$,
$\frac{t^{-\alpha}}{\Gamma(1 - \alpha)} = \frac{2\sin(\pi\alpha)}{\pi}
\int_0^\infty s^{2\alpha - 1} \mathrm{e}^{-t s^2}\,\mathrm{d}s$. -/
theorem yuanAgrawal_rpow_sub_sin {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    t ^ (-α) / Real.Gamma (1 - α) =
      (2 * Real.sin (Real.pi * α) / Real.pi) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (2 * α - 1) * Real.exp (-t * s ^ 2) := by
  rw [yuanAgrawal_rpow_sub hα0 hα1 ht, Real.Gamma_mul_Gamma_one_sub, div_div_eq_mul_div]

end YuanAgrawal

/-! ### 4. Quadrature-Combined Fractional Kernel and Complete Monotonicity -/

section CombinedKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quadrature-combined Riemann–Liouville fractional integral kernel on stratum $i \in \mathbb{N}$:
$K_{\gamma, \alpha, \varphi, i}(r) =
\sum_{k = 0}^{N - 1} \gamma_k \varphi(\alpha_k) \frac{r^{i - \alpha_k - 1}}{\Gamma(i - \alpha_k)}$.
-/
noncomputable def combinedFractionalKernel {N : ℕ} (γ α : Fin N → ℝ) (φ : ℝ → ℝ)
    (i : ℕ) (r : ℝ) : ℝ :=
  ∑ k : Fin N, γ k * φ (α k) * (r ^ ((i : ℝ) - α k - 1) / Real.Gamma ((i : ℝ) - α k))

/-- Definitional unfolding of `MeasureTheory.combinedFractionalKernel`. -/
lemma combinedFractionalKernel_def {N : ℕ} (γ α : Fin N → ℝ) (φ : ℝ → ℝ) (i : ℕ) (r : ℝ) :
    combinedFractionalKernel γ α φ i r =
      ∑ k : Fin N, γ k * φ (α k) * (r ^ ((i : ℝ) - α k - 1) / Real.Gamma ((i : ℝ) - α k)) := by
  rw [combinedFractionalKernel]

/-- Local integrability of `combinedFractionalKernel γ α φ i` on $(0, T)$ whenever
$\alpha_k \in (i - 1, i)$ for all $k$ and $T \ge 0$. -/
theorem integrableOn_combinedFractionalKernel_Ioo {N : ℕ} (γ α : Fin N → ℝ) (φ : ℝ → ℝ)
    {i : ℕ} (hα : ∀ k, α k ∈ Set.Ioo ((i : ℝ) - 1) (i : ℝ)) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (combinedFractionalKernel γ α φ i) (Set.Ioo 0 T) := by
  rw [show combinedFractionalKernel γ α φ i = fun r ↦
      ∑ k : Fin N, γ k * φ (α k) * (r ^ ((i : ℝ) - α k - 1) / Real.Gamma ((i : ℝ) - α k))
    from funext (combinedFractionalKernel_def γ α φ i)]
  refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
  have hrpow : IntegrableOn (fun r : ℝ ↦ r ^ ((i : ℝ) - α k - 1)) (Set.Ioo 0 T) := by
    have hi : IntervalIntegrable (fun r : ℝ ↦ r ^ ((i : ℝ) - α k - 1)) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith [(hα k).2])
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp hi
  have hmul := hrpow.const_mul (γ k * φ (α k) / Real.Gamma ((i : ℝ) - α k))
  exact IntegrableOn.congr_fun hmul (fun r _ ↦ by ring) measurableSet_Ioo

/-- **Fubini finite-sum interchange for quadrature-combined Caputo derivatives**: on a real Banach
space $E$, for $i \ge 1$, $\alpha_k \in (i - 1, i)$, $t \ge 0$, and $u^{(i)}$ continuous on
$[0, t]$,
$\sum_{k = 0}^{N - 1} \gamma_k \varphi(\alpha_k) ({}^C D_{0^+}^{i, \alpha_k} u)(t) =
\int_{(0, t)} K_{\gamma, \alpha, \varphi, i}(t - s) u^{(i)}(s)\,\mathrm{d}s$. -/
theorem sum_caputoDerivOrder_eq_integral_combinedFractionalKernel
    {N : ℕ} (γ α : Fin N → ℝ) (φ : ℝ → ℝ) {i : ℕ} (hi : 1 ≤ i)
    (hα : ∀ k, α k ∈ Set.Ioo ((i : ℝ) - 1) (i : ℝ)) {t : ℝ} (ht : 0 ≤ t)
    {u : ℝ → E} (hu : ContinuousOn (iteratedDeriv i u) (Set.Icc 0 t)) :
    (∑ k : Fin N, (γ k * φ (α k)) • caputoDerivOrder i (α k) 0 u t) =
      ∫ s in Set.Ioo 0 t, combinedFractionalKernel γ α φ i (t - s) • iteratedDeriv i u s := by
  have hi_pos : 1 ≤ i := hi
  have ht_nn : 0 ≤ t := ht
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      IntegrableOn (fun s ↦ (γ k * φ (α k) *
        ((t - s) ^ ((i : ℝ) - α k - 1) / Real.Gamma ((i : ℝ) - α k))) • iteratedDeriv i u s)
        (Set.Ioo 0 t) := by
    intro k _
    have hrl : IntegrableOn
        (fun s ↦ ((t - s) ^ ((i : ℝ) - α k - 1) / Real.Gamma ((i : ℝ) - α k)) •
          iteratedDeriv i u s) (Set.Ioo 0 t) :=
      (riemannLiouvilleIntegrable_iff).mp
        (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr (hα k).2) hu)
    exact IntegrableOn.congr_fun (Integrable.smul (γ k * φ (α k)) hrl)
      (fun s _ ↦ smul_smul _ _ _) measurableSet_Ioo
  have hterm : ∀ k : Fin N, (γ k * φ (α k)) • caputoDerivOrder i (α k) 0 u t =
      ∫ s in Set.Ioo 0 t, (γ k * φ (α k) *
        ((t - s) ^ ((i : ℝ) - α k - 1) / Real.Gamma ((i : ℝ) - α k))) • iteratedDeriv i u s := by
    intro k
    rw [caputoDerivOrder_def, riemannLiouvilleIntegral_def, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_smul]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [combinedFractionalKernel_def, Finset.sum_smul]

/-- Complete monotonicity on $(0, \infty)$ of the Riemann–Liouville power kernel
$r \mapsto r^{-\alpha} / \Gamma(1 - \alpha)$ for $0 < \alpha < 1$. -/
theorem isCompletelyMonotoneOnIoi_rlKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.IsCompletelyMonotoneOnIoi fun r : ℝ ↦ r ^ (-α) / Real.Gamma (1 - α) := by
  have hpow : TauCeti.IsCompletelyMonotoneOnIoi (fun r : ℝ ↦ r ^ (-α)) :=
    TauCeti.isCompletelyMonotoneOnIoi_rpow_neg hα0.le
  have hinv : 0 ≤ (Real.Gamma (1 - α))⁻¹ :=
    inv_nonneg.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
  exact (hpow.smul hinv).congr fun r _ ↦ by rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Complete monotonicity on $(0, \infty)$ of the quadrature-combined order-$1$ kernel
`combinedFractionalKernel γ α φ 1` when $\alpha_k \in (0, 1)$ and $\gamma_k \varphi(\alpha_k) \ge 0$
for every $k$. -/
theorem isCompletelyMonotoneOnIoi_combinedFractionalKernel {N : ℕ} (γ α : Fin N → ℝ)
    (φ : ℝ → ℝ) (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1) (hnonneg : ∀ k, 0 ≤ γ k * φ (α k)) :
    TauCeti.IsCompletelyMonotoneOnIoi (combinedFractionalKernel γ α φ 1) := by
  have hzero : TauCeti.IsCompletelyMonotoneOnIoi (0 : ℝ → ℝ) :=
    (TauCeti.isCompletelyMonotone_const le_rfl).isCompletelyMonotoneOnIoi
  have hsum : TauCeti.IsCompletelyMonotoneOnIoi
      (∑ k : Fin N, fun r : ℝ ↦ γ k * φ (α k) * (r ^ (-α k) / Real.Gamma (1 - α k))) := by
    refine Finset.sum_induction _ TauCeti.IsCompletelyMonotoneOnIoi
      (fun _ _ hf hg ↦ hf.add hg) hzero fun k _ ↦ ?_
    exact ((isCompletelyMonotoneOnIoi_rlKernel (hα k).1 (hα k).2).smul (hnonneg k)).congr
      fun r _ ↦ rfl
  refine hsum.congr fun r _ ↦ ?_
  rw [Finset.sum_apply, combinedFractionalKernel_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_one, show (1 : ℝ) - α k - 1 = -α k by ring]

/-- Signed decomposition of `combinedFractionalKernel` via $\varphi = \varphi^+ - \varphi^-$. -/
theorem combinedFractionalKernel_posPart_sub_negPart {N : ℕ} (γ α : Fin N → ℝ) (φ : ℝ → ℝ)
    (i : ℕ) (r : ℝ) :
    combinedFractionalKernel γ α φ i r =
      combinedFractionalKernel γ α (φ⁺ : ℝ → ℝ) i r -
        combinedFractionalKernel γ α (φ⁻ : ℝ → ℝ) i r := by
  simp only [combinedFractionalKernel_def, Pi.posPart_apply, Pi.negPart_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit : φ (α k) = (φ (α k))⁺ - (φ (α k))⁻ := (posPart_sub_negPart (φ (α k))).symm
  conv_lhs => rw [hsplit]
  ring

/-- Difference of completely monotone kernels representation for signed weight functions $\varphi$
with nonnegative quadrature weights $\gamma_k \ge 0$ and $\alpha_k \in (0, 1)$. -/
theorem exists_isCompletelyMonotoneOnIoi_sub_combinedFractionalKernel {N : ℕ}
    (γ α : Fin N → ℝ) (φ : ℝ → ℝ) (hγ : ∀ k, 0 ≤ γ k)
    (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ K₁ K₂ : ℝ → ℝ,
      TauCeti.IsCompletelyMonotoneOnIoi K₁ ∧
      TauCeti.IsCompletelyMonotoneOnIoi K₂ ∧
      ∀ r, combinedFractionalKernel γ α φ 1 r = K₁ r - K₂ r := by
  refine ⟨combinedFractionalKernel γ α (φ⁺ : ℝ → ℝ) 1,
    combinedFractionalKernel γ α (φ⁻ : ℝ → ℝ) 1,
    isCompletelyMonotoneOnIoi_combinedFractionalKernel γ α (φ⁺ : ℝ → ℝ) hα
      (fun k ↦ mul_nonneg (hγ k) (posPart_nonneg (φ (α k)))),
    isCompletelyMonotoneOnIoi_combinedFractionalKernel γ α (φ⁻ : ℝ → ℝ) hα
      (fun k ↦ mul_nonneg (hγ k) (negPart_nonneg (φ (α k)))),
    fun r ↦ combinedFractionalKernel_posPart_sub_negPart γ α φ 1 r⟩

/-- Signed splitting of `distributedOrderCaputo` via $\varphi = \varphi^+ - \varphi^-$. -/
theorem distributedOrderCaputo_posPart_sub_negPart {φ : ℝ → ℝ} {θ : ℕ} {a t : ℝ} {f : ℝ → E}
    (hpos : IntervalIntegrable (fun α ↦ (φ⁺ : ℝ → ℝ) α • caputoDerivative α a f t) volume 0 θ)
    (hneg : IntervalIntegrable (fun α ↦ (φ⁻ : ℝ → ℝ) α • caputoDerivative α a f t) volume 0 θ) :
    distributedOrderCaputo φ θ a f t =
      distributedOrderCaputo (φ⁺ : ℝ → ℝ) θ a f t -
        distributedOrderCaputo (φ⁻ : ℝ → ℝ) θ a f t := by
  rw [distributedOrderCaputo, distributedOrderCaputo, distributedOrderCaputo,
    ← intervalIntegral.integral_sub hpos hneg]
  refine intervalIntegral.integral_congr fun α _ ↦ ?_
  simp only [Pi.posPart_apply, Pi.negPart_apply, ← sub_smul, posPart_sub_negPart]

end CombinedKernel

/-! ### 5. Exponential-Sum Fractional Modes and Convolution Error Estimate -/

section ExpModes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponential-sum fractional history mode
$y(t) = w \int_0^t \mathrm{e}^{-\lambda (t - s)} g(s)\,\mathrm{d}s$. -/
noncomputable def expMode (w lam : ℝ) (g : ℝ → E) (t : ℝ) : E :=
  w • ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • g s

/-- Definitional unfolding of `MeasureTheory.expMode`. -/
lemma expMode_def (w lam : ℝ) (g : ℝ → E) (t : ℝ) :
    expMode w lam g t = w • ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • g s := by
  rw [expMode]

/-- At initial time $t = 0$, `expMode w lam g 0 = 0`. -/
@[simp, grind =] theorem expMode_zero (w lam : ℝ) (g : ℝ → E) :
    expMode w lam g 0 = 0 := by
  simp [expMode]

/-- `expMode` maps the zero function to `0`. -/
@[simp, grind =] theorem expMode_zero_fun (w lam t : ℝ) :
    expMode w lam (0 : ℝ → E) t = 0 := by
  simp [expMode]

/-- `expMode` commutes with real scalar multiplication. -/
@[simp, grind =] theorem expMode_smul (w lam c : ℝ) (g : ℝ → E) (t : ℝ) :
    expMode w lam (c • g) t = c • expMode w lam g t := by
  rw [expMode, expMode]
  have hcongr : (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • (c • g) s) =
      ∫ s in (0 : ℝ)..t, c • (Real.exp (-lam * (t - s)) • g s) :=
    intervalIntegral.integral_congr fun s _ ↦ smul_comm (Real.exp (-lam * (t - s))) c (g s)
  rw [hcongr, intervalIntegral.integral_smul, smul_comm]

/-- Additivity of `expMode` in the forcing function $g$. -/
theorem expMode_add (w lam : ℝ) {g₁ g₂ : ℝ → E} {t : ℝ}
    (hg₁ : IntervalIntegrable (fun s ↦ Real.exp (-lam * (t - s)) • g₁ s) volume 0 t)
    (hg₂ : IntervalIntegrable (fun s ↦ Real.exp (-lam * (t - s)) • g₂ s) volume 0 t) :
    expMode w lam (g₁ + g₂) t = expMode w lam g₁ t + expMode w lam g₂ t := by
  rw [expMode, expMode, expMode]
  have hcongr : (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • (g₁ + g₂) s) =
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • g₁ s + Real.exp (-lam * (t - s)) • g₂ s :=
    intervalIntegral.integral_congr fun s _ ↦ smul_add (Real.exp (-lam * (t - s))) (g₁ s) (g₂ s)
  rw [hcongr, intervalIntegral.integral_add hg₁ hg₂, smul_add]

private lemma expMode_eq_mul_integral_exp (w lam : ℝ) (g : ℝ → E) (x : ℝ) :
    expMode w lam g x =
      (w * Real.exp (-lam * x)) • ∫ s in (0 : ℝ)..x, Real.exp (lam * s) • g s := by
  rw [expMode]
  have hcongr : (∫ s in (0 : ℝ)..x, Real.exp (-lam * (x - s)) • g s) =
      ∫ s in (0 : ℝ)..x, Real.exp (-lam * x) • (Real.exp (lam * s) • g s) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [smul_smul, ← Real.exp_add, show -lam * x + lam * s = -lam * (x - s) by ring]
  rw [hcongr, intervalIntegral.integral_smul, smul_smul]

private lemma continuousOn_exp_mul_smul (lam : ℝ) {g : ℝ → E} {T : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun s : ℝ ↦ Real.exp (lam * s) • g s) (Set.Icc 0 T) :=
  (continuous_const.mul continuous_id).rexp.continuousOn.smul hg

private lemma expMode_product_deriv (w lam : ℝ) (g : ℝ → E) (t : ℝ) :
    (w * Real.exp (-lam * t)) • (Real.exp (lam * t) • g t) +
      (w * (-lam * Real.exp (-lam * t))) • (∫ s in (0 : ℝ)..t, Real.exp (lam * s) • g s) =
      -lam • expMode w lam g t + w • g t := by
  rw [expMode_eq_mul_integral_exp, smul_smul, smul_smul,
    mul_assoc w (Real.exp (-lam * t)) (Real.exp (lam * t)), ← Real.exp_add,
    show -lam * t + lam * t = 0 by ring, Real.exp_zero, mul_one, add_comm]
  congr 1
  rw [show w * (-lam * Real.exp (-lam * t)) = -lam * (w * Real.exp (-lam * t)) by ring]

/-- **Mode ODE on $(0, T)$**: on a real Banach space $E$, if $g$ is continuous on $[0, T]$ and
$t \in (0, T)$, then $y(t) = w \int_0^t \mathrm{e}^{-\lambda(t - s)} g(s)\,\mathrm{d}s$ satisfies
$y'(t) = -\lambda y(t) + w g(t)$. -/
theorem expMode_hasDerivAt [CompleteSpace E] (w lam : ℝ) {g : ℝ → E} {T t : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (expMode w lam g) (-lam • expMode w lam g t + w • g t) t := by
  let H : ℝ → E := fun x ↦ ∫ s in (0 : ℝ)..x, Real.exp (lam * s) • g s
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (lam * s) • g s) (Set.Icc 0 T) :=
    continuousOn_exp_mul_smul lam hg
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (lam * s) • g s) volume 0 t :=
    (hcont.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
  have hH : HasDerivAt H (Real.exp (lam * t) • g t) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hcont.mono Ioo_subset_Icc_self |>.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hcont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hc : HasDerivAt (fun x : ℝ ↦ w * Real.exp (-lam * x))
      (w * (-lam * Real.exp (-lam * t))) t := by
    convert (((hasDerivAt_id' t).const_mul (-lam)).exp).const_mul w using 1
    ring
  have hev : expMode w lam g =ᶠ[𝓝 t] (fun x ↦ (w * Real.exp (-lam * x)) • H x) :=
    Eventually.of_forall fun x ↦ expMode_eq_mul_integral_exp w lam g x
  have hcongr := (hc.smul hH).congr_of_eventuallyEq hev
  rwa [expMode_product_deriv] at hcongr

/-- **Right-hand derivative at $t = 0$**: on a real Banach space $E$, if $T > 0$ and $g$ is
continuous on $[0, T]$, then `expMode w lam g` has right derivative $w g(0)$ within $[0, \infty)$ at
$0$. -/
theorem expMode_hasDerivWithinAt_zero [CompleteSpace E] (w lam : ℝ) {g : ℝ → E} {T : ℝ}
    (hT : 0 < T) (hg : ContinuousOn g (Set.Icc 0 T)) :
    HasDerivWithinAt (expMode w lam g) (w • g 0) (Set.Ici 0) 0 := by
  let h : ℝ → E := fun s ↦ Real.exp (lam * s) • g s
  have hcont : ContinuousOn h (Set.Icc 0 T) := continuousOn_exp_mul_smul lam hg
  have hmeas : StronglyMeasurableAtFilter h (𝓝[>] 0) volume := by
    refine ⟨Set.Ioo 0 T, Ioo_mem_nhdsGT hT, ?_⟩
    exact (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hcw : ContinuousWithinAt h (Set.Ioi 0) 0 :=
    (hcont.continuousWithinAt ⟨le_rfl, hT.le⟩).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hT))
  have hint0 : IntervalIntegrable h volume 0 0 := by
    refine (hcont.mono ?_).intervalIntegrable
    rw [uIcc_self]
    exact singleton_subset_iff.mpr ⟨le_rfl, hT.le⟩
  have hH : HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, h s) (h 0) (Set.Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right hint0 hmeas hcw
  have hc : HasDerivWithinAt (fun x : ℝ ↦ w * Real.exp (-lam * x))
      (w * (-lam * Real.exp (-lam * 0))) (Set.Ici 0) 0 := by
    convert ((((hasDerivAt_id' 0).const_mul (-lam)).exp).const_mul w).hasDerivWithinAt using 1
    ring
  have hev : expMode w lam g =ᶠ[𝓝[Set.Ici 0] 0]
      (fun x ↦ (w * Real.exp (-lam * x)) • ∫ s in (0 : ℝ)..x, h s) :=
    Eventually.of_forall fun x ↦ expMode_eq_mul_integral_exp w lam g x
  have hcongr := (hc.smul hH).congr_of_eventuallyEq hev (expMode_eq_mul_integral_exp w lam g 0)
  have hval : (w * Real.exp (-lam * 0)) • h 0 +
      (w * (-lam * Real.exp (-lam * 0))) • (∫ s in (0 : ℝ)..(0 : ℝ), h s) = w • g 0 := by
    simp [h]
  rwa [hval] at hcongr

private lemma continuousOn_expMode (w lam : ℝ) {g : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (expMode w lam g) (Set.Icc 0 T) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (lam * s) • g s) (Set.Icc 0 T) :=
    continuousOn_exp_mul_smul lam hg
  have hprim : ContinuousOn
      (riemannLiouvilleIntegral 1 0 (fun s : ℝ ↦ Real.exp (lam * s) • g s)) (Set.Icc 0 T) :=
    continuousOn_riemannLiouvilleIntegral one_pos hT hcont
  have hmul : ContinuousOn (fun x : ℝ ↦ (w * Real.exp (-lam * x)) •
      riemannLiouvilleIntegral 1 0 (fun s : ℝ ↦ Real.exp (lam * s) • g s) x) (Set.Icc 0 T) :=
    (continuous_const.mul (continuous_const.mul continuous_id).rexp).continuousOn.smul hprim
  refine hmul.congr fun x hx ↦ ?_
  dsimp only
  rw [expMode_eq_mul_integral_exp, riemannLiouvilleIntegral_one,
    intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]

/-- **Initial-value uniqueness for exponential-sum modes**: on a real Banach space $E$, if $g$ is
continuous on $[0, T]$ and $y : \mathbb{R} \to E$ is continuous on $[0, T]$ with $y(0) = 0$ and
$y'(t) = -\lambda y(t) + w g(t)$ on $(0, T)$, then $y(t) = \mathrm{expMode}(w, \lambda, g, t)$
for all $t \in [0, T]$. -/
theorem eq_expMode_of_deriv_eq [CompleteSpace E] (w lam : ℝ) {g y : ℝ → E} {T : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy0 : y 0 = 0)
    (hy_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt y (-lam • y t + w • g t) t) :
    ∀ t ∈ Set.Icc 0 T, y t = expMode w lam g t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hy0, expMode_zero]
  · have hT_pos : 0 < T := ht_pos.trans_le ht.2
    let z : ℝ → E := fun x ↦ Real.exp (lam * x) • (y x - expMode w lam g x)
    have hz_cont : ContinuousOn z (Set.Icc 0 T) :=
      (continuous_const.mul continuous_id).rexp.continuousOn.smul
        (hy_cont.sub (continuousOn_expMode w lam hT_pos.le hg))
    have hz0 : z 0 = 0 := by simp [z, hy0]
    have hz_deriv : ∀ x ∈ Set.Ioo 0 T, HasDerivAt z 0 x := by
      intro x hx
      have hd := (hy_deriv x hx).sub (expMode_hasDerivAt w lam hg hx)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id' x).const_mul lam).exp
      have hzero : Real.exp (lam * x) •
          ((-lam • y x + w • g x) - (-lam • expMode w lam g x + w • g x)) +
          (lam * Real.exp (lam * x)) • (y x - expMode w lam g x) = 0 := by
        have hsub : (-lam • y x + w • g x) - (-lam • expMode w lam g x + w • g x) =
            -lam • (y x - expMode w lam g x) := by
          rw [smul_sub]
          abel
        rw [hsub, smul_smul, ← add_smul,
          show Real.exp (lam * x) * -lam + lam * Real.exp (lam * x) = 0 by ring, zero_smul]
      convert hexp.smul hd using 1
      exact hzero.symm
    have hle_eps : ∀ ε ∈ Set.Ioo 0 t, ‖z t‖ ≤ ‖z ε‖ := by
      intro ε hε
      have hIcc : Set.Icc ε T ⊆ Set.Icc 0 T := Icc_subset_Icc_left hε.1.le
      have hIco : Set.Ico ε T ⊆ Set.Ioo 0 T := fun x hx ↦ ⟨hε.1.trans_le hx.1, hx.2⟩
      exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (hz_cont.mono hIcc) (fun x hx ↦ (hz_deriv x (hIco hx)).hasDerivWithinAt)
        (le_rfl : ‖z ε‖ ≤ ‖z ε‖) (fun _ ↦ hasDerivAt_const _ ‖z ε‖)
        (fun x _ ↦ by simp) ⟨hε.2.le, ht.2⟩
    have hnorm_tendsto : Tendsto (fun ε ↦ ‖z ε‖) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto z (𝓝[>] 0) (𝓝 (z 0)) :=
        (hz_cont.continuousWithinAt ⟨le_rfl, hT_pos.le⟩).tendsto.mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hT_pos))
      simpa [hz0] using h0.norm
    have hzt_ev : ∀ᶠ ε in 𝓝[>] 0, ‖z t‖ ≤ ‖z ε‖ := by
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
      exact hle_eps ε hε
    have hzt_le : ‖z t‖ ≤ 0 := ge_of_tendsto hnorm_tendsto hzt_ev
    have hzt : z t = 0 := norm_le_zero_iff.mp hzt_le
    have hsub : y t - expMode w lam g t = 0 :=
      (smul_eq_zero_iff_right (Real.exp_ne_zero (lam * t))).mp hzt
    exact sub_eq_zero.mp hsub

omit [NormedSpace ℝ E] in
private lemma continuousOn_Icc_integrableOn_Ioo {f : ℝ → E} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntegrableOn f (Set.Ioo a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hdom : IntegrableOn (fun _ : ℝ ↦ C) (Set.Ioo a b) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  exact hdom.mono' ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hC s (Ioo_subset_Icc_self hs))

/-- **Quantitative kernel-compression convolution error bound**: for $t \ge 0$, $K$ integrable on
$(0, t)$, and $g$ continuous on $[0, t]$ with $\|g(s)\| \le M$ on $[0, t]$,
$\left\|\int_{(0, t)} K(t - s) g(s)\,\mathrm{d}s -
\sum_{j = 0}^{m - 1} \mathrm{expMode}(w_j, \lambda_j, g, t)\right\| \le
\left(\int_{(0, t)} \left|K(r) - \sum_{j = 0}^{m - 1} w_j \mathrm{e}^{-\lambda_j r}\right|\,
\mathrm{d}r\right) M$. -/
theorem norm_integral_kernel_sub_sum_expMode_le {m : ℕ} (w lam : Fin m → ℝ)
    {K : ℝ → ℝ} {g : ℝ → E} {t M : ℝ} (ht : 0 ≤ t)
    (hK : IntegrableOn K (Set.Ioo 0 t)) (hg : ContinuousOn g (Set.Icc 0 t))
    (hM : ∀ s ∈ Set.Icc 0 t, ‖g s‖ ≤ M) :
    ‖(∫ s in Set.Ioo 0 t, K (t - s) • g s) - ∑ j : Fin m, expMode (w j) (lam j) g t‖ ≤
      (∫ r in Set.Ioo 0 t, |K r - ∑ j : Fin m, w j * Real.exp (-lam j * r)|) * M := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hM_nn : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, ht_pos.le⟩)
    let EK : ℝ → ℝ := fun r ↦ ∑ j : Fin m, w j * Real.exp (-lam j * r)
    have hEK_cont : Continuous EK :=
      continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_const.mul continuous_id).rexp)
    have hmode_int : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        IntegrableOn (fun s ↦ (w j * Real.exp (-lam j * (t - s))) • g s) (Set.Ioo 0 t) := by
      intro j _
      refine continuousOn_Icc_integrableOn_Ioo ?_
      exact (continuous_const.mul
        ((continuous_const.mul (continuous_const.sub continuous_id)).rexp)).continuousOn.smul hg
    have hmode_eq : ∀ j : Fin m, expMode (w j) (lam j) g t =
        ∫ s in Set.Ioo 0 t, (w j * Real.exp (-lam j * (t - s))) • g s := by
      intro j
      rw [expMode_def, intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo,
        ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_smul]
    have hsum_eq : (∑ j : Fin m, expMode (w j) (lam j) g t) =
        ∫ s in Set.Ioo 0 t, EK (t - s) • g s := by
      simp_rw [hmode_eq]
      rw [← integral_finsetSum Finset.univ hmode_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [← Finset.sum_smul]
    have hK_sub : IntegrableOn (fun s ↦ K (t - s)) (Set.Ioo 0 t) := by
      have hi : IntervalIntegrable K volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mpr hK
      have hic := (hi.comp_sub_left t).symm
      rw [sub_self, sub_zero] at hic
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp hic
    have hEK_sub : IntegrableOn (fun s ↦ EK (t - s)) (Set.Ioo 0 t) :=
      continuousOn_Icc_integrableOn_Ioo
        (hEK_cont.comp (continuous_const.sub continuous_id)).continuousOn
    have hKg_int : IntegrableOn (fun s ↦ K (t - s) • g s) (Set.Ioo 0 t) := by
      refine (hK_sub.norm.mul_const M).mono'
        (hK_sub.aestronglyMeasurable.smul
          ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hM s (Ioo_subset_Icc_self hs)) (norm_nonneg _)
    have hEKg_int : IntegrableOn (fun s ↦ EK (t - s) • g s) (Set.Ioo 0 t) := by
      refine continuousOn_Icc_integrableOn_Ioo ?_
      exact (hEK_cont.comp (continuous_const.sub continuous_id)).continuousOn.smul hg
    have hdiff_eq : (∫ s in Set.Ioo 0 t, K (t - s) • g s) -
        ∑ j : Fin m, expMode (w j) (lam j) g t =
        ∫ s in Set.Ioo 0 t, (K (t - s) - EK (t - s)) • g s := by
      rw [hsum_eq, ← integral_sub hKg_int hEKg_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [sub_smul]
    have hdom : IntegrableOn (fun s ↦ |K (t - s) - EK (t - s)| * M) (Set.Ioo 0 t) :=
      (hK_sub.sub hEK_sub).norm.mul_const M
    rw [hdiff_eq]
    calc ‖∫ s in Set.Ioo 0 t, (K (t - s) - EK (t - s)) • g s‖
        ≤ ∫ s in Set.Ioo 0 t, |K (t - s) - EK (t - s)| * M := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM s (Ioo_subset_Icc_self hs)) (abs_nonneg _)
      _ = (∫ r in Set.Ioo 0 t, |K r - EK r|) * M := by
          rw [integral_mul_const]
          congr 1
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le ht_pos.le,
            ← intervalIntegral.integral_of_le ht_pos.le]
          have hcomp := intervalIntegral.integral_comp_sub_left (fun r ↦ |K r - EK r|) t
            (a := 0) (b := t)
          simpa only [sub_self, sub_zero] using hcomp

end ExpModes

/-! ### 6. Laplace Transform, Partial Fractions Bridge, and Sharpness Witnesses -/

section LaplaceAndWitnesses

/-- Half-line Laplace transform of $t \mapsto t^{-\alpha}$ for $\alpha < 1$ and $s > 0$:
$\int_0^\infty \mathrm{e}^{-s t} t^{-\alpha}\,\mathrm{d}t = \Gamma(1 - \alpha) s^{\alpha - 1}$. -/
theorem integral_Ioi_exp_neg_mul_rpow_neg {α s : ℝ} (hα : α < 1) (hs : 0 < s) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (-α)) =
      Real.Gamma (1 - α) * s ^ (α - 1) := by
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (-α)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 - α) - 1) * Real.exp (-s * t ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Real.rpow_one, show (1 - α) - 1 = -α by ring, mul_comm]
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1 - α - 1) (b := s)
    one_pos (by linarith) hs]
  simp only [show 1 - α - 1 + 1 = 1 - α by ring, div_one]
  rw [mul_one, show -(1 - α) = α - 1 by ring, mul_comm]

/-- Half-line Laplace transform of a finite exponential sum: for $s + \lambda_j > 0$ ($\forall j$),
$\int_0^\infty \mathrm{e}^{-s t}
\left(\sum_{j = 0}^{m - 1} w_j \mathrm{e}^{-\lambda_j t}\right)\,\mathrm{d}t =
\sum_{j = 0}^{m - 1} \frac{w_j}{s + \lambda_j}$. -/
theorem integral_Ioi_exp_neg_mul_sum_exp {m : ℕ} (w lam : Fin m → ℝ) {s : ℝ}
    (hs : ∀ j, 0 < s + lam j) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (∑ j : Fin m, w j * Real.exp (-lam j * t))) =
      ∑ j : Fin m, w j / (s + lam j) := by
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-s * t) * (∑ j : Fin m, w j * Real.exp (-lam j * t))) =
      ∫ t in Set.Ioi (0 : ℝ), ∑ j : Fin m, w j * Real.exp (-(s + lam j) * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      IntegrableOn (fun t : ℝ ↦ w j * Real.exp (-(s + lam j) * t)) (Set.Ioi 0) := fun j _ ↦
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hs j)) 0).const_mul (w j)
  rw [hcongr, integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (hs j)) 0]
  simp only [mul_zero, Real.exp_zero]
  have hsj : s + lam j ≠ 0 := (hs j).ne'
  field_simp [hsj]

private lemma distributedOrderCaputo_gamma_id_witness :
    distributedOrderCaputo (fun α ↦ Real.Gamma (2 - α)) 1 0 (id : ℝ → ℝ) 1 = 1 := by
  rw [distributedOrderCaputo_def, Nat.cast_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hcongr : (∫ α in Set.Ioo (0 : ℝ) 1,
      Real.Gamma (2 - α) • caputoDerivative α 0 (id : ℝ → ℝ) 1) =
      ∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
    have hα' : α ∈ Set.Ioo (((1 : ℕ) : ℝ) - 1) ((1 : ℕ) : ℝ) := by simpa using hα
    rw [caputoDerivative_of_mem_Ioo le_rfl hα', caputoDerivOrder_one_id hα.2 zero_le_one,
      Real.one_rpow, one_div, smul_eq_mul,
      mul_inv_cancel₀ (Real.Gamma_pos_of_pos (by linarith [hα.2])).ne']
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

/-- Non-vacuity witness for the distributed-order Caputo operator: for
$\varphi(\alpha) = \Gamma(2 - \alpha)$ on $[0, 1]$, $a = 0$, $f = \mathrm{id}$, and $t = 1$,
$({}^C D_{0^+}^\varphi \mathrm{id})(1) = 1 \neq 0$. -/
theorem exists_distributedOrderCaputo_witness :
    ∃ (φ : ℝ → ℝ) (θ : ℕ) (a : ℝ) (f : ℝ → ℝ) (t : ℝ),
      0 < θ ∧ a < t ∧ (∀ α ∈ Set.Icc (0 : ℝ) θ, 0 < φ α) ∧
        distributedOrderCaputo φ θ a f t = 1 ∧ distributedOrderCaputo φ θ a f t ≠ 0 := by
  refine ⟨fun α ↦ Real.Gamma (2 - α), 1, 0, id, 1, Nat.one_pos, zero_lt_one, ?_,
    distributedOrderCaputo_gamma_id_witness, ?_⟩
  · intro α hα
    rw [Nat.cast_one] at hα
    exact Real.Gamma_pos_of_pos (by linarith [hα.2])
  · rw [distributedOrderCaputo_gamma_id_witness]
    exact one_ne_zero

/-- Sharpness witness for `isCompletelyMonotoneOnIoi_combinedFractionalKernel`: a negative weight
breaks complete monotonicity on $(0, \infty)$. -/
theorem exists_not_isCompletelyMonotoneOnIoi_rlKernel_neg_weight :
    ∃ (w α : ℝ), w < 0 ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ TauCeti.IsCompletelyMonotoneOnIoi (fun r : ℝ ↦ w * (r ^ (-α) / Real.Gamma (1 - α))) := by
  refine ⟨-1, 1 / 2, by norm_num, ⟨by norm_num, by norm_num⟩, fun hcm ↦ ?_⟩
  have hnn := hcm.nonneg zero_lt_one
  have hpos : 0 < (Real.Gamma (1 - 1 / 2 : ℝ))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))
  rw [Real.one_rpow (-(1 / 2 : ℝ)), one_div] at hnn
  linarith

end LaplaceAndWitnesses

end MeasureTheory

namespace Polynomial

/-- Explicit partial-fraction identity over any field $F$: for pairwise distinct
$\lambda_0, \dots, \lambda_{m-1} \in F$ and $p \in F[X]$ with $\deg(p) < m$ (or $p = 0$),
$\frac{p(s)}{\prod_{j=0}^{m-1} (s + \lambda_j)} =
\sum_{j=0}^{m-1} \frac{p(-\lambda_j) / \prod_{k \ne j} (\lambda_k - \lambda_j)}{s + \lambda_j}$
whenever $s + \lambda_j \ne 0$ for all $j$. -/
theorem div_prod_X_add_eq_sum_inv_explicit {F : Type*} [Field F] {m : ℕ}
    {lam : Fin m → F} (hlam : Function.Injective lam) {p : F[X]}
    (hp : p.natDegree < m ∨ p = 0) {s : F} (hs : ∀ j, s + lam j ≠ 0) :
    p.eval s / ∏ j : Fin m, (s + lam j) =
      ∑ j : Fin m,
        (p.eval (-lam j) / ∏ k ∈ Finset.univ.erase j, (lam k - lam j)) / (s + lam j) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hp0 : p = 0 := hp.elim (fun h ↦ by omega) id
    simp [hp0]
  · let v : Fin m → F := fun j ↦ -lam j
    have hv : Set.InjOn v (Finset.univ : Finset (Fin m)) := fun j _ k _ hjk ↦
      hlam (neg_inj.mp hjk)
    let q : F[X] := Lagrange.interpolate Finset.univ v (fun j ↦ p.eval (v j))
    have hp_deg : p.degree < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      rcases eq_or_ne p 0 with rfl | hpne
      · rw [degree_zero]
        exact WithBot.bot_lt_coe m
      · rw [degree_eq_natDegree hpne]
        exact_mod_cast hp.elim id (fun h ↦ absurd h hpne)
    have hq_deg : q.degree < (Finset.univ : Finset (Fin m)).card :=
      Lagrange.degree_interpolate_lt (fun j ↦ p.eval (v j)) hv
    have heval : ∀ j ∈ (Finset.univ : Finset (Fin m)), p.eval (v j) = q.eval (v j) :=
      fun j hj ↦ (Lagrange.eval_interpolate_at_node (fun j ↦ p.eval (v j)) hv hj).symm
    have hpq : p = q :=
      eq_of_degrees_lt_of_eval_index_eq Finset.univ hv hp_deg hq_deg heval
    have hbasis : ∀ j : Fin m,
        (Lagrange.basis Finset.univ v j).eval s =
          (∏ k : Fin m, (s + lam k)) /
            ((s + lam j) * ∏ k ∈ Finset.univ.erase j, (lam k - lam j)) := by
      intro j
      rw [Lagrange.basis, eval_prod]
      have hcongr : (∏ k ∈ Finset.univ.erase j, (Lagrange.basisDivisor (v j) (v k)).eval s) =
          ∏ k ∈ Finset.univ.erase j, (s + lam k) / (lam k - lam j) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, v]
        rw [show -lam j - -lam k = lam k - lam j by ring,
          show s - -lam k = s + lam k by ring, inv_mul_eq_div]
      rw [hcongr, Finset.prod_div_distrib]
      have hprod_s : ∏ k ∈ Finset.univ.erase j, (s + lam k) =
          (∏ k : Fin m, (s + lam k)) / (s + lam j) := by
        rw [eq_div_iff (hs j), mul_comm]
        exact Finset.mul_prod_erase Finset.univ (fun k ↦ s + lam k) (Finset.mem_univ j)
      rw [hprod_s, div_div]
    have hprod_ne : (∏ k : Fin m, (s + lam k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hs k
    calc p.eval s / ∏ j : Fin m, (s + lam j)
        = q.eval s / ∏ j : Fin m, (s + lam j) := by rw [hpq]
      _ = (∑ j : Fin m, p.eval (-lam j) * (Lagrange.basis Finset.univ v j).eval s) /
            ∏ j : Fin m, (s + lam j) := by
          simp only [q, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, v]
      _ = ∑ j : Fin m,
            (p.eval (-lam j) * (Lagrange.basis Finset.univ v j).eval s) /
              ∏ k : Fin m, (s + lam k) := Finset.sum_div _ _ _
      _ = ∑ j : Fin m,
            (p.eval (-lam j) / ∏ k ∈ Finset.univ.erase j, (lam k - lam j)) / (s + lam j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hbasis j]
          have hdiff_ne : (∏ k ∈ Finset.univ.erase j, (lam k - lam j)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k hk ↦
              sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp hk).1 (hlam h))
          field_simp [hprod_ne, hs j, hdiff_ne]

/-- **Partial-fraction decomposition over arbitrary fields**: for pairwise distinct
$\lambda_0, \dots, \lambda_{m-1} \in F$ and $p \in F[X]$ with $\deg(p) < m$ (or $p = 0$),
there exist weights $w_0, \dots, w_{m-1} \in F$ independent of $s$ such that
$\frac{p(s)}{\prod_{j=0}^{m-1} (s + \lambda_j)} =
\sum_{j=0}^{m-1} \frac{w_j}{s + \lambda_j}$ whenever $s + \lambda_j \ne 0$ for all $j$. -/
theorem div_prod_X_add_eq_sum_inv {F : Type*} [Field F] {m : ℕ}
    {lam : Fin m → F} (hlam : Function.Injective lam) {p : F[X]}
    (hp : p.natDegree < m ∨ p = 0) :
    ∃ w : Fin m → F, ∀ s : F, (∀ j, s + lam j ≠ 0) →
      p.eval s / ∏ j : Fin m, (s + lam j) = ∑ j : Fin m, w j / (s + lam j) :=
  ⟨fun j ↦ p.eval (-lam j) / ∏ k ∈ Finset.univ.erase j, (lam k - lam j),
    fun _ hs ↦ div_prod_X_add_eq_sum_inv_explicit hlam hp hs⟩

end Polynomial
