module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Scalar Unit-Delay Differential Equations, Green Kernels, and Critical Angle Theory

This module develops foundational real-analytic theory for scalar first-order linear retarded
differential equations of unit delay
$$\dot{\rho}(\tau) = a \rho(\tau) - \rho(\tau - 1)$$
and their rescaled angular counterparts
$$\frac{dr}{d\phi}(\phi) = \cot(\alpha)\, r(\phi)
  - \frac{r(\phi - (2\pi + \alpha))}{\sin(\alpha)},
  \qquad \alpha \in \left(0, \frac{\pi}{2}\right).$$

1. **Characteristic quasipolynomial trichotomy** (`ODE.scalarRetardedCharFun`): strict convexity of
   $\lambda \mapsto \lambda + e^{-\lambda} - a$, unique global minimum $1 - a$ at $\lambda = 0$,
   absence of real roots for $a < 1$, unique double root $\lambda = 0$ for $a = 1$, and unique
   simple negative and positive roots $\lambda^- < 0 < \lambda^+$ for $a > 1$, together with the
   associated exponential and affine-linear fundamental solutions.
2. **Method-of-steps retarded Green kernel** (`ODE.retardedKernelTerm`, `ODE.retardedGreenKernel`):
   infinite-series definition
   $$g_a(\tau) = \sum_{k=0}^\infty (-1)^k e^{a(\tau - k)}
     \frac{(\tau - k)^k}{k!} \mathbf{1}_{[k, \infty)}(\tau),$$
   summability and exact equality with finite partial sums up to $\lfloor \tau \rfloor$, continuity
   on $[0, \infty)$, right-differentiability for all $\tau \ge 0$, and classical differentiability
   solving $\dot{g}_a(\tau) = a g_a(\tau) - g_a(\tau - 1)$ on $(0, \infty) \setminus \{1\}$.
3. **Monotonicity and divergence comparison principle**: if $a \ge 1$ and a continuous trajectory
   $\rho$ on $[0, \infty)$ satisfies $\dot{\rho}(\tau) \ge a \rho(\tau) - \rho(\tau - 1)$ on
   $[1, \infty)$ with $0 < \rho(\tau) < \rho(1)$ on $[0, 1)$, then $\rho$ is strictly increasing on
   $[1, \infty)$, grows at least linearly when $a = 1$, and grows exponentially when $a > 1$.
4. **Angular delay rescaling and critical angle** (`ODE.angleDelayExpRate`,
   `ODE.angleDelayRescaledParam`, `ODE.criticalDelayAngle`, `ODE.criticalDelayRatio`,
   `ODE.criticalDelayGrowthRate`, `ODE.angleDelayGreenKernel`): strict decrease of
   $$\alpha \mapsto (2\pi + \alpha)\cot(\alpha)
     - \ln\!\left(\frac{2\pi + \alpha}{\sin(\alpha)}\right)$$
   on $(0, \pi/2)$, unique existence of the critical angle $\bar{\alpha} \in (0, \pi/2)$ where this
   parameter equals $1$, and sharp rational bounds enclosing $\bar{\alpha}$,
   $\bar{\sigma} = 1 / \cos(\bar{\alpha}) > 2$, and $\bar{c} > 0$.

## Main declarations

- `ODE.scalarRetardedCharFun`, `ODE.strictConvexOn_scalarRetardedCharFun`,
  `ODE.scalarRetardedCharFun_ne_zero_of_lt_one`, `ODE.scalarRetardedCharFun_eq_zero_at_one_iff`,
  `ODE.existsUnique_neg_pos_roots_scalarRetardedCharFun`: characteristic root trichotomy.
- `ODE.hasDerivAt_exp_sol_unitDelay`, `ODE.hasDerivAt_const_sol_unitDelay_one`,
  `ODE.hasDerivAt_id_sol_unitDelay_one`: exponential and polynomial eigensolutions.
- `ODE.retardedKernelTerm`, `ODE.summable_retardedKernelTerm`, `ODE.retardedGreenKernel`,
  `ODE.retardedGreenKernel_eq_sum_range`, `ODE.continuousOn_retardedGreenKernel_Ici`,
  `ODE.hasDerivWithinAt_retardedGreenKernel_Ici`,
  `ODE.hasDerivAt_retardedGreenKernel_of_pos_ne_one`: retarded Green kernel and differential law.
- `ODE.strictMonoOn_of_unitDelay_subsolution`, `ODE.linear_lower_bound_of_unitDelay_one`,
  `ODE.exp_lower_bound_of_unitDelay_gt_one`: divergence comparison theorems.
- `ODE.angleDelayExpRate`, `ODE.angleDelayRescaledParam`,
  `ODE.strictAntiOn_angleDelayRescaledParam`, `ODE.existsUnique_criticalDelayAngle`,
  `ODE.criticalDelayAngle`, `ODE.criticalDelayRatio`, `ODE.criticalDelayGrowthRate`,
  `ODE.two_lt_criticalDelayRatio`, `ODE.angleDelayGreenKernel`: angular delay kernel and critical
  constants.
-/

@[expose] public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Set Topology
open scoped Real

namespace ODE

/-! ### 1. Characteristic Quasipolynomial and Real Root Trichotomy -/

section Characteristic

/-- Characteristic function $\chi_a(\lambda) = \lambda + e^{-\lambda} - a$ of the scalar unit-delay
equation $\dot{\rho}(\tau) = a \rho(\tau) - \rho(\tau - 1)$. -/
def scalarRetardedCharFun (a lam : ℝ) : ℝ :=
  lam + Real.exp (-lam) - a

/-- Definitional unfolding of `ODE.scalarRetardedCharFun`. -/
theorem scalarRetardedCharFun_def (a : ℝ) :
    scalarRetardedCharFun a = fun lam ↦ lam + Real.exp (-lam) - a :=
  rfl

/-- Pointwise evaluation of `ODE.scalarRetardedCharFun`. -/
@[simp, grind =]
theorem scalarRetardedCharFun_apply (a lam : ℝ) :
    scalarRetardedCharFun a lam = lam + Real.exp (-lam) - a :=
  rfl

private lemma hasDerivAt_scalarRetardedCharFun (a lam : ℝ) :
    HasDerivAt (scalarRetardedCharFun a) (1 - Real.exp (-lam)) lam := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 lam := hasDerivAt_id lam
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-lam)) lam := by
    simpa using ((hasDerivAt_id lam).neg).exp
  simpa [scalarRetardedCharFun_def, sub_eq_add_neg] using (h1.add h2).sub_const a

private lemma continuous_scalarRetardedCharFun (a : ℝ) :
    Continuous (scalarRetardedCharFun a) :=
  continuous_iff_continuousAt.mpr fun lam ↦ (hasDerivAt_scalarRetardedCharFun a lam).continuousAt

/-- For every real parameter $a$, the characteristic function
$\lambda \mapsto \lambda + e^{-\lambda} - a$ is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_scalarRetardedCharFun (a : ℝ) :
    StrictConvexOn ℝ univ (scalarRetardedCharFun a) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  let z := u * x + v * y
  have hzx_ne : z - x ≠ 0 := by
    have : z - x = v * (y - x) := by dsimp [z]; linear_combination x * huv
    rw [this]
    exact mul_ne_zero hv.ne' (sub_ne_zero.mpr hxy.symm)
  have hzy_ne : z - y ≠ 0 := by
    have : z - y = u * (x - y) := by dsimp [z]; linear_combination y * huv
    rw [this]
    exact mul_ne_zero hu.ne' (sub_ne_zero.mpr hxy)
  have he1 : (z - x) + 1 < Real.exp (z - x) := Real.add_one_lt_exp hzx_ne
  have he2 : (z - y) + 1 < Real.exp (z - y) := Real.add_one_lt_exp hzy_ne
  have hm1 := mul_lt_mul_of_pos_left he1 (mul_pos hu (Real.exp_pos (-z)))
  have hm2 := mul_lt_mul_of_pos_left he2 (mul_pos hv (Real.exp_pos (-z)))
  have hr1 : u * Real.exp (-z) * Real.exp (z - x) = u * Real.exp (-x) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hr2 : v * Real.exp (-z) * Real.exp (z - y) = v * Real.exp (-y) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hr1] at hm1
  rw [hr2] at hm2
  have hsum := add_lt_add hm1 hm2
  have hlhs : u * Real.exp (-z) * ((z - x) + 1) + v * Real.exp (-z) * ((z - y) + 1) =
      Real.exp (-z) := by
    have hbal : u * (z - x) + v * (z - y) = 0 := by
      dsimp [z]
      linear_combination z * huv
    calc
      u * Real.exp (-z) * ((z - x) + 1) + v * Real.exp (-z) * ((z - y) + 1)
          = ((u + v) + (u * (z - x) + v * (z - y))) * Real.exp (-z) := by ring
      _ = (1 + 0) * Real.exp (-z) := by rw [huv, hbal]
      _ = Real.exp (-z) := by ring
  rw [hlhs] at hsum
  simp only [scalarRetardedCharFun_apply, smul_eq_mul]
  change z + Real.exp (-z) - a < u * (x + Real.exp (-x) - a) + v * (y + Real.exp (-y) - a)
  have hlin : u * x + v * y - a = u * (x - a) + v * (y - a) := by linear_combination a * huv
  dsimp [z] at hsum ⊢
  linarith

/-- Global lower bound $1 - a \le \lambda + e^{-\lambda} - a$ for all $\lambda \in \mathbb{R}$. -/
theorem one_sub_le_scalarRetardedCharFun (a lam : ℝ) :
    1 - a ≤ scalarRetardedCharFun a lam := by
  have h := Real.add_one_le_exp (-lam)
  linarith [scalarRetardedCharFun_apply a lam]

/-- When $a < 1$, the characteristic function $\chi_a$ has no real zeros. -/
theorem scalarRetardedCharFun_ne_zero_of_lt_one {a : ℝ} (ha : a < 1) (lam : ℝ) :
    scalarRetardedCharFun a lam ≠ 0 := by
  have h := one_sub_le_scalarRetardedCharFun a lam
  linarith

/-- At the critical parameter $a = 1$, $\chi_1(\lambda) = 0$ if and only if $\lambda = 0$. -/
theorem scalarRetardedCharFun_eq_zero_at_one_iff (lam : ℝ) :
    scalarRetardedCharFun 1 lam = 0 ↔ lam = 0 := by
  constructor
  · intro h
    by_contra hne
    have hexp : (-lam) + 1 < Real.exp (-lam) := Real.add_one_lt_exp (neg_ne_zero.mpr hne)
    linarith [scalarRetardedCharFun_apply 1 lam]
  · rintro rfl
    simp

private lemma strictMonoOn_scalarRetardedCharFun_Ici (a : ℝ) :
    StrictMonoOn (scalarRetardedCharFun a) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_scalarRetardedCharFun a).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_scalarRetardedCharFun a x).deriv]
  have hexp : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hx])
  linarith

private lemma strictAntiOn_scalarRetardedCharFun_Iic (a : ℝ) :
    StrictAntiOn (scalarRetardedCharFun a) (Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0) (continuous_scalarRetardedCharFun a).continuousOn
    fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [(hasDerivAt_scalarRetardedCharFun a x).deriv]
  have hexp : 1 < Real.exp (-x) := Real.one_lt_exp_iff.mpr (by linarith [mem_Iio.mp hx])
  linarith

/-- When $a > 1$, the characteristic function $\chi_a$ possesses a unique negative real root
$\lambda^- < 0$ and a unique positive real root $\lambda^+ > 0$. -/
theorem existsUnique_neg_pos_roots_scalarRetardedCharFun {a : ℝ} (ha : 1 < a) :
    (∃! lamNeg : ℝ, lamNeg < 0 ∧ scalarRetardedCharFun a lamNeg = 0) ∧
      (∃! lamPos : ℝ, 0 < lamPos ∧ scalarRetardedCharFun a lamPos = 0) := by
  have h0 : scalarRetardedCharFun a 0 < 0 := by
    simp only [scalarRetardedCharFun_apply, neg_zero, Real.exp_zero]
    linarith
  constructor
  · -- Negative root on [-2*a, 0]
    let L : ℝ := -(2 * a)
    have hL_neg : L < 0 := by dsimp [L]; linarith
    have hL_val : 0 < scalarRetardedCharFun a L := by
      simp only [scalarRetardedCharFun_apply]
      have hquad : 1 + (-L) + (-L) ^ 2 / 2 ≤ Real.exp (-L) := by
        have hsum := Real.sum_le_exp_of_nonneg (by dsimp [L]; linarith : 0 ≤ -L) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one] at hsum
        linarith
      dsimp [L] at hquad ⊢
      nlinarith
    have hivt : (0 : ℝ) ∈ scalarRetardedCharFun a '' Icc L 0 :=
      intermediate_value_Icc' hL_neg.le (continuous_scalarRetardedCharFun a).continuousOn
        ⟨h0.le, hL_val.le⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := hivt
    have hr_neg : r < 0 := lt_of_le_of_ne hr_mem.2 (by rintro rfl; linarith)
    refine ⟨r, ⟨hr_neg, hr_eq⟩, fun y ⟨hy_neg, hy_eq⟩ ↦ ?_⟩
    rcases lt_trichotomy y r with hyr | rfl | hry
    · have := strictAntiOn_scalarRetardedCharFun_Iic a hy_neg.le hr_neg.le hyr
      linarith
    · rfl
    · have := strictAntiOn_scalarRetardedCharFun_Iic a hr_neg.le hy_neg.le hry
      linarith
  · -- Positive root on [0, a]
    have ha_pos : 0 < a := by linarith
    have ha_val : 0 < scalarRetardedCharFun a a := by
      simp only [scalarRetardedCharFun_apply]
      linarith [Real.exp_pos (-a)]
    have hivt : (0 : ℝ) ∈ scalarRetardedCharFun a '' Icc 0 a :=
      intermediate_value_Icc ha_pos.le (continuous_scalarRetardedCharFun a).continuousOn
        ⟨h0.le, ha_val.le⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := hivt
    have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 (by rintro rfl; linarith)
    refine ⟨r, ⟨hr_pos, hr_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
    rcases lt_trichotomy y r with hyr | rfl | hry
    · have := strictMonoOn_scalarRetardedCharFun_Ici a hy_pos.le hr_pos.le hyr
      linarith
    · rfl
    · have := strictMonoOn_scalarRetardedCharFun_Ici a hr_pos.le hy_pos.le hry
      linarith

/-- Any real root $\lambda$ of $\chi_a(\lambda) = 0$ yields an exact exponential solution
$\rho(\tau) = e^{\lambda \tau}$ of $\dot{\rho}(\tau) = a \rho(\tau) - \rho(\tau - 1)$. -/
theorem hasDerivAt_exp_sol_unitDelay {a lam : ℝ} (hroot : scalarRetardedCharFun a lam = 0)
    (τ : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (lam * t))
      (a * Real.exp (lam * τ) - Real.exp (lam * (τ - 1))) τ := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t)) (lam * Real.exp (lam * τ)) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul lam).exp
  refine hd.congr_deriv ?_
  have hlam : lam = a - Real.exp (-lam) := by
    linarith [scalarRetardedCharFun_apply a lam]
  calc
    lam * Real.exp (lam * τ)
        = (a - Real.exp (-lam)) * Real.exp (lam * τ) := congrArg (· * Real.exp (lam * τ)) hlam
    _ = a * Real.exp (lam * τ) - Real.exp (-lam) * Real.exp (lam * τ) := by ring
    _ = a * Real.exp (lam * τ) - Real.exp (lam * (τ - 1)) := by
      rw [← Real.exp_add]
      congr 2
      ring

/-- At $a = 1$, the constant function $\rho(\tau) = 1$ solves
$\dot{\rho}(\tau) = \rho(\tau) - \rho(\tau - 1)$. -/
theorem hasDerivAt_const_sol_unitDelay_one (τ : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) ((1 : ℝ) * 1 - 1) τ := by
  simpa using hasDerivAt_const τ (1 : ℝ)

/-- At $a = 1$, the linear function $\rho(\tau) = \tau$ solves
$\dot{\rho}(\tau) = \rho(\tau) - \rho(\tau - 1)$. -/
theorem hasDerivAt_id_sol_unitDelay_one (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t) ((1 : ℝ) * τ - (τ - 1)) τ :=
  (hasDerivAt_id τ).congr_deriv (by ring)

end Characteristic

/-! ### 2. Method-of-Steps Retarded Green Kernel -/

section GreenKernel

/-- The $k$-th method-of-steps summand
$(-1)^k e^{a(\tau - k)} \frac{(\tau - k)^k}{k!} \mathbf{1}_{[k, \infty)}(\tau)$ of the scalar
unit-delay Green kernel. -/
def retardedKernelTerm (a : ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  if (k : ℝ) ≤ τ then
    (-1 : ℝ) ^ k * Real.exp (a * (τ - k)) * (τ - k) ^ k / (Nat.factorial k : ℝ)
  else 0

/-- Definitional unfolding of `ODE.retardedKernelTerm`. -/
theorem retardedKernelTerm_def (a : ℝ) (k : ℕ) (τ : ℝ) :
    retardedKernelTerm a k τ =
      if (k : ℝ) ≤ τ then
        (-1 : ℝ) ^ k * Real.exp (a * (τ - k)) * (τ - k) ^ k / (Nat.factorial k : ℝ)
      else 0 :=
  rfl

private lemma retardedKernelTerm_eq_zero_of_lt (a : ℝ) {k : ℕ} {τ : ℝ} (h : τ < (k : ℝ)) :
    retardedKernelTerm a k τ = 0 := by
  simp [retardedKernelTerm_def, not_le.mpr h]

/-- For every real $a$ and $\tau$, only finitely many summands `ODE.retardedKernelTerm a k τ` are
nonzero, so the infinite series over $k \in \mathbb{N}$ is unconditionally summable. -/
theorem summable_retardedKernelTerm (a τ : ℝ) :
    Summable (fun k : ℕ ↦ retardedKernelTerm a k τ) := by
  refine summable_of_ne_finset_zero (s := Finset.range (Nat.floor (max τ 0) + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  apply retardedKernelTerm_eq_zero_of_lt
  by_cases hτ : 0 ≤ τ
  · have hlt : max τ 0 < (k : ℝ) :=
      (Nat.lt_floor_add_one (max τ 0)).trans_le (by exact_mod_cast hk)
    simpa [max_eq_left hτ] using hlt
  · have : (0 : ℝ) < (k : ℝ) := by
      have hk1 : 1 ≤ k := le_trans (by simp) hk
      exact_mod_cast hk1
    linarith

/-- The scalar retarded Green kernel
$$g_a(\tau) = \sum_{k=0}^\infty (-1)^k e^{a(\tau - k)}
  \frac{(\tau - k)^k}{k!} \mathbf{1}_{[k, \infty)}(\tau).$$ -/
def retardedGreenKernel (a τ : ℝ) : ℝ :=
  ∑' k : ℕ, retardedKernelTerm a k τ

/-- Definitional unfolding of `ODE.retardedGreenKernel`. -/
theorem retardedGreenKernel_def (a τ : ℝ) :
    retardedGreenKernel a τ = ∑' k : ℕ, retardedKernelTerm a k τ :=
  rfl

/-- For $\tau < 0$, the retarded Green kernel vanishes identically. -/
@[simp, grind =]
theorem retardedGreenKernel_of_neg (a : ℝ) {τ : ℝ} (hτ : τ < 0) :
    retardedGreenKernel a τ = 0 := by
  rw [retardedGreenKernel_def]
  have hz : (fun k : ℕ ↦ retardedKernelTerm a k τ) = fun _ ↦ 0 := by
    ext k
    exact retardedKernelTerm_eq_zero_of_lt a (lt_of_lt_of_le hτ (Nat.cast_nonneg k))
  simp [hz]

/-- For $\tau \ge 0$ and any integer $N$ with $\tau < N + 1$, `ODE.retardedGreenKernel` equals the
finite sum over `Finset.range (N + 1)`. -/
theorem retardedGreenKernel_eq_sum_range_of_lt (a : ℝ) {τ : ℝ} {N : ℕ}
    (hN : τ < ((N + 1 : ℕ) : ℝ)) :
    retardedGreenKernel a τ = ∑ k ∈ Finset.range (N + 1), retardedKernelTerm a k τ := by
  rw [retardedGreenKernel_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact retardedKernelTerm_eq_zero_of_lt a (hN.trans_le (by exact_mod_cast hk))

/-- For $\tau \ge 0$, `ODE.retardedGreenKernel a τ` equals the finite sum over
`0 ≤ k ≤ ⌊τ⌋`. -/
theorem retardedGreenKernel_eq_sum_range (a : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    retardedGreenKernel a τ =
      ∑ k ∈ Finset.range (Nat.floor τ + 1),
        (-1 : ℝ) ^ k * Real.exp (a * (τ - k)) * (τ - k) ^ k / (Nat.factorial k : ℝ) := by
  have hlt : τ < ((Nat.floor τ + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one τ
  rw [retardedGreenKernel_eq_sum_range_of_lt a hlt]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hkle : (k : ℝ) ≤ τ := (Nat.cast_le.mpr hk).trans (Nat.floor_le hτ)
  simp [retardedKernelTerm_def, hkle]

/-- At $\tau = 0$, the retarded Green kernel takes unit jump value $g_a(0) = 1$. -/
@[simp, grind =]
theorem retardedGreenKernel_zero (a : ℝ) :
    retardedGreenKernel a 0 = 1 := by
  rw [retardedGreenKernel_eq_sum_range a le_rfl]
  simp

/-- On the initial interval $[0, 1)$, $g_a(\tau) = e^{a \tau}$. -/
theorem retardedGreenKernel_of_mem_Ico_zero_one (a : ℝ) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) :
    retardedGreenKernel a τ = Real.exp (a * τ) := by
  have hfl : Nat.floor τ = 0 := Nat.floor_eq_zero.mpr hτ.2
  rw [retardedGreenKernel_eq_sum_range a hτ.1, hfl]
  simp

private lemma continuous_retardedKernelTerm_of_one_le (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Continuous (retardedKernelTerm a k) := by
  have hcont_pos : Continuous fun τ : ℝ ↦
      (-1 : ℝ) ^ k * Real.exp (a * (τ - k)) * (τ - k) ^ k / (Nat.factorial k : ℝ) := by
    fun_prop
  refine continuous_iff_continuousAt.mpr fun τ ↦ ?_
  rcases lt_trichotomy τ (k : ℝ) with hlt | rfl | hgt
  · have hev : retardedKernelTerm a k =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact retardedKernelTerm_eq_zero_of_lt a hx
    exact continuousAt_const.congr hev.symm
  · have hzero_at_k :
        (-1 : ℝ) ^ k * Real.exp (a * ((k : ℝ) - k)) * ((k : ℝ) - k) ^ k /
          (Nat.factorial k : ℝ) = 0 := by
      have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
      rw [sub_self, zero_pow hk0]
      ring
    have hval_at_k : retardedKernelTerm a k (k : ℝ) = 0 := by
      simp only [retardedKernelTerm_def, le_rfl, ↓reduceIte]
      exact hzero_at_k
    rw [ContinuousAt, hval_at_k]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have h1 := Metric.tendsto_nhds.mp (hcont_pos.tendsto (k : ℝ)) ε hε
    rw [hzero_at_k] at h1
    filter_upwards [h1] with x hx
    by_cases hkx : (k : ℝ) ≤ x
    · simpa [retardedKernelTerm_def, hkx] using hx
    · simp [retardedKernelTerm_def, hkx, hε]
  · have hev : retardedKernelTerm a k =ᶠ[𝓝 τ] fun x ↦
        (-1 : ℝ) ^ k * Real.exp (a * (x - k)) * (x - k) ^ k / (Nat.factorial k : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      simp [retardedKernelTerm_def, le_of_lt hx]
    exact (hcont_pos.continuousAt).congr hev.symm

/-- The retarded Green kernel $g_a$ is continuous on $[0, \infty)$. -/
theorem continuousOn_retardedGreenKernel_Ici (a : ℝ) :
    ContinuousOn (retardedGreenKernel a) (Ici 0) := by
  intro τ₀ hτ₀
  let N := Nat.floor τ₀ + 1
  have hlt : τ₀ < ((N + 1 : ℕ) : ℝ) := by
    dsimp [N]
    have h1 := Nat.lt_floor_add_one τ₀
    push_cast at h1 ⊢
    linarith
  have hcont_sum : ContinuousOn
      (fun τ ↦ ∑ k ∈ Finset.range (N + 1), retardedKernelTerm a k τ) (Ici 0) := by
    have hall : ∀ m : ℕ, ContinuousOn
        (fun τ ↦ ∑ k ∈ Finset.range m, retardedKernelTerm a k τ) (Ici 0) := by
      intro m
      induction m with
      | zero => simp [continuousOn_const]
      | succ m ih =>
          have hm : ContinuousOn (retardedKernelTerm a m) (Ici 0) := by
            rcases eq_or_ne m 0 with rfl | hm0
            · have hcont0 : ContinuousOn (fun τ : ℝ ↦ Real.exp (a * τ)) (Ici 0) := by fun_prop
              exact hcont0.congr fun x hx ↦ by simp [retardedKernelTerm_def, mem_Ici.mp hx]
            · exact (continuous_retardedKernelTerm_of_one_le a
                (Nat.one_le_iff_ne_zero.mpr hm0)).continuousOn
          have hadd : ContinuousOn
              (fun τ ↦ (∑ k ∈ Finset.range m, retardedKernelTerm a k τ) +
                retardedKernelTerm a m τ) (Ici 0) := ih.add hm
          simpa only [Finset.sum_range_succ] using hadd
    exact hall (N + 1)
  have hev : retardedGreenKernel a =ᶠ[𝓝[Ici 0] τ₀]
      fun τ ↦ ∑ k ∈ Finset.range (N + 1), retardedKernelTerm a k τ := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with x hx
    exact retardedGreenKernel_eq_sum_range_of_lt a hx
  exact (hcont_sum τ₀ hτ₀).congr_of_eventuallyEq hev
    (retardedGreenKernel_eq_sum_range_of_lt a hlt)

private lemma hasDerivAt_smoothTerm (a : ℝ) (k : ℕ) (τ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ (-1 : ℝ) ^ (k + 1) * Real.exp (a * (x - (k + 1 : ℕ))) *
        (x - (k + 1 : ℕ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
      (a * ((-1 : ℝ) ^ (k + 1) * Real.exp (a * (τ - (k + 1 : ℕ))) *
          (τ - (k + 1 : ℕ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) -
        (-1 : ℝ) ^ k * Real.exp (a * (τ - 1 - k)) *
          (τ - 1 - k) ^ k / (Nat.factorial k : ℝ)) τ := by
  let c : ℝ := (k + 1 : ℕ)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (a * (x - c)))
      (a * Real.exp (a * (τ - c))) τ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ a * (x - c)) a τ := by
      simpa using ((hasDerivAt_id τ).sub_const c).const_mul a
    simpa [mul_comm] using hlin.exp
  have hpow : HasDerivAt (fun x : ℝ ↦ (x - c) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (τ - c) ^ k) τ := by
    have hsub_d : HasDerivAt (fun x : ℝ ↦ x - c) 1 τ := by
      simpa using (hasDerivAt_id τ).sub_const c
    simpa [Pi.pow_def] using hsub_d.pow (k + 1)
  have hprod := (hexp.const_mul ((-1 : ℝ) ^ (k + 1))).mul hpow
  have hdiv := hprod.div_const (Nat.factorial (k + 1) : ℝ)
  refine hdiv.congr_deriv ?_
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  have hkc_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfk_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsub : τ - c = τ - 1 - (k : ℝ) := by
    dsimp [c]
    push_cast
    ring
  rw [hfac, pow_succ (-1 : ℝ) k]
  rw [hsub]
  field_simp [hkc_ne, hfk_ne]
  ring

private lemma hasDerivWithinAt_retardedKernelTerm_succ_Ici (a : ℝ) (k : ℕ) (τ : ℝ) :
    HasDerivWithinAt (retardedKernelTerm a (k + 1))
      (a * retardedKernelTerm a (k + 1) τ - retardedKernelTerm a k (τ - 1)) (Ici τ) τ := by
  rcases lt_or_ge τ ((k + 1 : ℕ) : ℝ) with hlt | hge
  · have hlt' : τ - 1 < (k : ℝ) := by
      push_cast at hlt
      linarith
    have hev : retardedKernelTerm a (k + 1) =ᶠ[𝓝[≥] τ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with x hx
      exact retardedKernelTerm_eq_zero_of_lt a hx
    have hd : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici τ) τ := hasDerivWithinAt_const τ _ 0
    refine (hd.congr_of_eventuallyEq hev (retardedKernelTerm_eq_zero_of_lt a hlt)).congr_deriv ?_
    rw [retardedKernelTerm_eq_zero_of_lt a hlt, retardedKernelTerm_eq_zero_of_lt a hlt']
    ring
  · have hge' : (k : ℝ) ≤ τ - 1 := by
      push_cast at hge
      linarith
    have hd := (hasDerivAt_smoothTerm a k τ).hasDerivWithinAt (s := Ici τ)
    have hev : retardedKernelTerm a (k + 1) =ᶠ[𝓝[≥] τ] fun x ↦
        (-1 : ℝ) ^ (k + 1) * Real.exp (a * (x - (k + 1 : ℕ))) *
          (x - (k + 1 : ℕ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hkx : ((k + 1 : ℕ) : ℝ) ≤ x := hge.trans (mem_Ici.mp hx)
      simp only [retardedKernelTerm_def, hkx, ↓reduceIte]
    have hval_τ : retardedKernelTerm a (k + 1) τ =
        (-1 : ℝ) ^ (k + 1) * Real.exp (a * (τ - (k + 1 : ℕ))) *
          (τ - (k + 1 : ℕ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      simp only [retardedKernelTerm_def, hge, ↓reduceIte]
    refine (hd.congr_of_eventuallyEq hev hval_τ).congr_deriv ?_
    rw [hval_τ]
    simp only [retardedKernelTerm_def, hge', ↓reduceIte]

/-- For every $\tau \ge 0$, the retarded Green kernel $g_a$ has right derivative
$a g_a(\tau) - g_a(\tau - 1)$. -/
theorem hasDerivWithinAt_retardedGreenKernel_Ici (a : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt (retardedGreenKernel a)
      (a * retardedGreenKernel a τ - retardedGreenKernel a (τ - 1)) (Ici τ) τ := by
  let M := Nat.floor τ
  let N := M + 1
  have hlt : τ < ((N + 1 : ℕ) : ℝ) := by
    dsimp [N, M]
    have h1 := Nat.lt_floor_add_one τ
    push_cast at h1 ⊢
    linarith
  have hd0 : HasDerivWithinAt (retardedKernelTerm a 0)
      (a * retardedKernelTerm a 0 τ) (Ici τ) τ := by
    have hexp : HasDerivWithinAt (fun x : ℝ ↦ Real.exp (a * x))
        (a * Real.exp (a * τ)) (Ici τ) τ := by
      simpa [mul_comm] using (((hasDerivAt_id τ).const_mul a).exp).hasDerivWithinAt
    have hev : retardedKernelTerm a 0 =ᶠ[𝓝[≥] τ] fun x ↦ Real.exp (a * x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [retardedKernelTerm_def, hτ.trans (mem_Ici.mp hx)]
    exact (hexp.congr_of_eventuallyEq hev (by simp [retardedKernelTerm_def, hτ])).congr_deriv
      (by simp [retardedKernelTerm_def, hτ])
  have hd_sum : HasDerivWithinAt
      (fun x ↦ retardedKernelTerm a 0 x +
        ∑ k ∈ Finset.range N, retardedKernelTerm a (k + 1) x)
      (a * retardedKernelTerm a 0 τ +
        ∑ k ∈ Finset.range N,
          (a * retardedKernelTerm a (k + 1) τ - retardedKernelTerm a k (τ - 1)))
      (Ici τ) τ :=
    hd0.add (HasDerivWithinAt.fun_sum fun k _ ↦
      hasDerivWithinAt_retardedKernelTerm_succ_Ici a k τ)
  have hev_sum : retardedGreenKernel a =ᶠ[𝓝[≥] τ] fun x ↦
      retardedKernelTerm a 0 x + ∑ k ∈ Finset.range N, retardedKernelTerm a (k + 1) x := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with x hx
    rw [retardedGreenKernel_eq_sum_range_of_lt a hx, Finset.sum_range_succ']
    ring
  have hval_τ : retardedGreenKernel a τ =
      retardedKernelTerm a 0 τ + ∑ k ∈ Finset.range N, retardedKernelTerm a (k + 1) τ := by
    rw [retardedGreenKernel_eq_sum_range_of_lt a hlt, Finset.sum_range_succ']
    ring
  have hlt_prev : τ - 1 < ((M + 1 : ℕ) : ℝ) := by
    dsimp [N] at hlt
    push_cast at hlt ⊢
    linarith
  have hval_prev : retardedGreenKernel a (τ - 1) =
      ∑ k ∈ Finset.range N, retardedKernelTerm a k (τ - 1) :=
    retardedGreenKernel_eq_sum_range_of_lt a hlt_prev
  refine (hd_sum.congr_of_eventuallyEq hev_sum hval_τ).congr_deriv ?_
  rw [hval_τ, hval_prev, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma hasDerivAt_retardedKernelTerm_succ_of_ne_one (a : ℝ) (k : ℕ) {τ : ℝ}
    (h1 : τ ≠ 1) :
    HasDerivAt (retardedKernelTerm a (k + 1))
      (a * retardedKernelTerm a (k + 1) τ - retardedKernelTerm a k (τ - 1)) τ := by
  rcases lt_trichotomy τ ((k + 1 : ℕ) : ℝ) with hlt | heq | hgt
  · have hlt' : τ - 1 < (k : ℝ) := by
      push_cast at hlt
      linarith
    have hev : retardedKernelTerm a (k + 1) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact retardedKernelTerm_eq_zero_of_lt a hx
    refine ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [retardedKernelTerm_eq_zero_of_lt a hlt, retardedKernelTerm_eq_zero_of_lt a hlt']
    ring
  · subst heq
    have hk_pos : 1 ≤ k := by
      rcases k with _ | k'
      · exfalso; exact h1 (by norm_num)
      · exact Nat.succ_le_succ (Nat.zero_le k')
    have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk_pos
    have hval_k : retardedKernelTerm a (k + 1) ((k + 1 : ℕ) : ℝ) = 0 := by
      simp [retardedKernelTerm_def]
    have hprev_k : retardedKernelTerm a k (((k + 1 : ℕ) : ℝ) - 1) = 0 := by
      have hsub : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      rw [hsub]
      simp [retardedKernelTerm_def, zero_pow hk0]
    have hd_right := hasDerivWithinAt_retardedKernelTerm_succ_Ici a k ((k + 1 : ℕ) : ℝ)
    rw [hval_k, hprev_k, mul_zero, sub_zero] at hd_right
    have hd_left : HasDerivWithinAt (retardedKernelTerm a (k + 1)) 0
        (Iic ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) := by
      refine (hasDerivWithinAt_const ((k + 1 : ℕ) : ℝ) (Iic ((k + 1 : ℕ) : ℝ)) (0 : ℝ)).congr
        (fun x hx ↦ ?_) hval_k
      rcases lt_or_eq_of_le (mem_Iic.mp hx) with hxl | rfl
      · exact retardedKernelTerm_eq_zero_of_lt a hxl
      · exact hval_k
    have hd_union := hd_left.union hd_right
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hd_union
    refine hd_union.congr_deriv ?_
    rw [hval_k, hprev_k]
    ring
  · have hge' : (k : ℝ) ≤ τ - 1 := by
      push_cast at hgt
      linarith
    have hev : retardedKernelTerm a (k + 1) =ᶠ[𝓝 τ] fun x ↦
        (-1 : ℝ) ^ (k + 1) * Real.exp (a * (x - (k + 1 : ℕ))) *
          (x - (k + 1 : ℕ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      simp only [retardedKernelTerm_def, le_of_lt hx, ↓reduceIte]
    refine ((hasDerivAt_smoothTerm a k τ).congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [retardedKernelTerm_def, le_of_lt hgt, hge', ↓reduceIte]

/-- For every $\tau > 0$ with $\tau \ne 1$, the retarded Green kernel $g_a$ is classically
differentiable at $\tau$ and satisfies $\dot{g}_a(\tau) = a g_a(\tau) - g_a(\tau - 1)$. -/
theorem hasDerivAt_retardedGreenKernel_of_pos_ne_one (a : ℝ) {τ : ℝ}
    (h0 : 0 < τ) (h1 : τ ≠ 1) :
    HasDerivAt (retardedGreenKernel a)
      (a * retardedGreenKernel a τ - retardedGreenKernel a (τ - 1)) τ := by
  let M := Nat.floor τ
  let N := M + 1
  have hlt : τ < ((N + 1 : ℕ) : ℝ) := by
    dsimp [N, M]
    have h := Nat.lt_floor_add_one τ
    push_cast at h ⊢
    linarith
  have hd0 : HasDerivAt (retardedKernelTerm a 0) (a * retardedKernelTerm a 0 τ) τ := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (a * Real.exp (a * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul a).exp
    have hev : retardedKernelTerm a 0 =ᶠ[𝓝 τ] fun x ↦ Real.exp (a * x) := by
      filter_upwards [Ioi_mem_nhds h0] with x hx
      simp [retardedKernelTerm_def, le_of_lt hx]
    exact (hexp.congr_of_eventuallyEq hev).congr_deriv (by simp [retardedKernelTerm_def, h0.le])
  have hd_sum : HasDerivAt
      (fun x ↦ retardedKernelTerm a 0 x +
        ∑ k ∈ Finset.range N, retardedKernelTerm a (k + 1) x)
      (a * retardedKernelTerm a 0 τ +
        ∑ k ∈ Finset.range N,
          (a * retardedKernelTerm a (k + 1) τ - retardedKernelTerm a k (τ - 1))) τ :=
    hd0.add (HasDerivAt.fun_sum fun k _ ↦
      hasDerivAt_retardedKernelTerm_succ_of_ne_one a k h1)
  have hev_sum : retardedGreenKernel a =ᶠ[𝓝 τ] fun x ↦
      retardedKernelTerm a 0 x + ∑ k ∈ Finset.range N, retardedKernelTerm a (k + 1) x := by
    filter_upwards [Iio_mem_nhds hlt] with x hx
    rw [retardedGreenKernel_eq_sum_range_of_lt a hx, Finset.sum_range_succ']
    ring
  have hval_τ : retardedGreenKernel a τ =
      retardedKernelTerm a 0 τ + ∑ k ∈ Finset.range N, retardedKernelTerm a (k + 1) τ := by
    rw [retardedGreenKernel_eq_sum_range_of_lt a hlt, Finset.sum_range_succ']
    ring
  have hlt_prev : τ - 1 < ((M + 1 : ℕ) : ℝ) := by
    dsimp [N] at hlt
    push_cast at hlt ⊢
    linarith
  have hval_prev : retardedGreenKernel a (τ - 1) =
      ∑ k ∈ Finset.range N, retardedKernelTerm a k (τ - 1) :=
    retardedGreenKernel_eq_sum_range_of_lt a hlt_prev
  refine (hd_sum.congr_of_eventuallyEq hev_sum).congr_deriv ?_
  rw [hval_τ, hval_prev, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end GreenKernel

/-! ### 3. Monotonicity and Divergence Comparison Principle -/

section Comparison

private lemma monotoneOn_Ici_of_deriv_right_nonneg {c : ℝ} {g g' : ℝ → ℝ}
    (hcont : ContinuousOn g (Ici c))
    (hd : ∀ x ≥ c, HasDerivWithinAt g (g' x) (Ici x) x)
    (hnn : ∀ x ≥ c, 0 ≤ g' x) :
    MonotoneOn g (Ici c) := by
  intro u hu v hv huv
  exact image_le_of_deriv_right_le_deriv_boundary (f := fun _ ↦ g u) (f' := fun _ ↦ 0)
    continuousOn_const (fun x _ ↦ hasDerivWithinAt_const x (Ici x) (g u)) le_rfl
    (hcont.mono fun x hx ↦ mem_Ici.mpr (le_trans (mem_Ici.mp hu) hx.1))
    (fun x hx ↦ hd x (le_trans (mem_Ici.mp hu) hx.1))
    (fun x hx ↦ hnn x (le_trans (mem_Ici.mp hu) hx.1))
    ⟨huv, le_rfl⟩

private lemma strictMonoOn_Icc_of_deriv_right_pos {a b : ℝ} {g g' : ℝ → ℝ}
    (hcont : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ico a b, HasDerivWithinAt g (g' x) (Ici x) x)
    (hpos : ∀ x ∈ Ico a b, 0 < g' x) :
    StrictMonoOn g (Icc a b) := by
  intro u hu v hv huv
  have hu_Ico : u ∈ Ico a b := ⟨hu.1, lt_of_lt_of_le huv hv.2⟩
  have hslope_tendsto :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl u)).mp (hd u hu_Ico).Ioi_of_Ici
  have hev_pos : ∀ᶠ z in 𝓝[>] u, 0 < slope g u z :=
    hslope_tendsto.eventually (Ioi_mem_nhds (hpos u hu_Ico))
  obtain ⟨z, hz_slope, hz_mem⟩ := (hev_pos.and (Ioo_mem_nhdsGT huv)).exists
  have hgu_lt_gz : g u < g z := by
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hz_mem.1)] at hz_slope
    linarith
  have hgz_le_gv : g z ≤ g v :=
    image_le_of_deriv_right_le_deriv_boundary (f := fun _ ↦ g z) (f' := fun _ ↦ 0)
      continuousOn_const (fun x _ ↦ hasDerivWithinAt_const x (Ici x) (g z)) le_rfl
      (hcont.mono fun x hx ↦ ⟨le_trans hu.1 (le_trans hz_mem.1.le hx.1), le_trans hx.2 hv.2⟩)
      (fun x hx ↦ hd x ⟨le_trans hu.1 (le_trans hz_mem.1.le hx.1), lt_of_lt_of_le hx.2 hv.2⟩)
      (fun x hx ↦ (hpos x ⟨le_trans hu.1 (le_trans hz_mem.1.le hx.1),
        lt_of_lt_of_le hx.2 hv.2⟩).le)
      ⟨hz_mem.2.le, le_rfl⟩
  exact lt_of_lt_of_le hgu_lt_gz hgz_le_gv

private lemma strictMonoOn_step_unitDelay {a : ℝ} (ha : 1 ≤ a) {ρ ρ' : ℝ → ℝ}
    (hcont : ContinuousOn ρ (Ici 0))
    (hderiv : ∀ τ ≥ 1, HasDerivWithinAt ρ (ρ' τ) (Ici τ) τ)
    (hsub : ∀ τ ≥ 1, a * ρ τ - ρ (τ - 1) ≤ ρ' τ)
    {k : ℕ}
    (hk_pos : ∀ τ ∈ Ico (k : ℝ) ((k : ℝ) + 1), 0 < ρ τ)
    (hk_lt : ∀ τ ∈ Ico (k : ℝ) ((k : ℝ) + 1), ρ τ < ρ ((k : ℝ) + 1)) :
    StrictMonoOn ρ (Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) := by
  let t₁ : ℝ := (k : ℝ) + 1
  let t₂ : ℝ := (k : ℝ) + 2
  have ht₁_ge_one : 1 ≤ t₁ := by dsimp [t₁]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcont_Icc : ContinuousOn ρ (Icc t₁ t₂) :=
    hcont.mono fun x hx ↦ mem_Ici.mpr (by linarith [hx.1])
  have hge_t1 : ∀ x ∈ Icc t₁ t₂, ρ t₁ ≤ ρ x := by
    intro x hx
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ ↦ ρ t₁) (f' := fun _ ↦ 0)
      continuousOn_const (fun y _ ↦ hasDerivWithinAt_const y (Ici y) (ρ t₁)) le_rfl hcont_Icc
      (fun y hy ↦ hderiv y (by linarith [hy.1])) (fun y hy hy_eq ↦ ?_) hx
    have hy_prev : y - 1 ∈ Ico (k : ℝ) ((k : ℝ) + 1) := by
      dsimp [t₁, t₂] at hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hprev_pos : 0 < ρ (y - 1) := hk_pos (y - 1) hy_prev
    have hprev_lt : ρ (y - 1) < ρ y := by
      rw [← hy_eq]
      exact hk_lt (y - 1) hy_prev
    have hρy_pos : 0 < ρ y := lt_trans hprev_pos hprev_lt
    have haρ : ρ y ≤ a * ρ y := le_mul_of_one_le_left hρy_pos.le ha
    linarith [hsub y (by linarith [hy.1])]
  refine strictMonoOn_Icc_of_deriv_right_pos hcont_Icc
    (fun x hx ↦ hderiv x (by linarith [hx.1])) fun x hx ↦ ?_
  have hx_ge : ρ t₁ ≤ ρ x := hge_t1 x ⟨hx.1, hx.2.le⟩
  have hx_prev : x - 1 ∈ Ico (k : ℝ) ((k : ℝ) + 1) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hprev_lt : ρ (x - 1) < ρ t₁ := hk_lt (x - 1) hx_prev
  have hρx_pos : 0 < ρ x := lt_of_lt_of_le (lt_trans (hk_pos (x - 1) hx_prev) hprev_lt) hx_ge
  have haρ : ρ x ≤ a * ρ x := le_mul_of_one_le_left hρx_pos.le ha
  linarith [hsub x (by linarith [hx.1])]

/-- Comparison principle for scalar unit-delay differential inequalities: if $a \ge 1$, $\rho$ is
continuous on $[0, \infty)$ with right derivative
$\dot{\rho}(\tau) \ge a \rho(\tau) - \rho(\tau - 1)$ for all $\tau \ge 1$, and
$0 < \rho(\tau) < \rho(1)$ for all $\tau \in [0, 1)$, then $\rho$ is strictly increasing on
$[1, \infty)$. -/
theorem strictMonoOn_of_unitDelay_subsolution {a : ℝ} (ha : 1 ≤ a) {ρ ρ' : ℝ → ℝ}
    (hcont : ContinuousOn ρ (Ici 0))
    (hderiv : ∀ τ ≥ 1, HasDerivWithinAt ρ (ρ' τ) (Ici τ) τ)
    (hsub : ∀ τ ≥ 1, a * ρ τ - ρ (τ - 1) ≤ ρ' τ)
    (hpos : ∀ τ ∈ Ico (0 : ℝ) 1, 0 < ρ τ)
    (hlt : ∀ τ ∈ Ico (0 : ℝ) 1, ρ τ < ρ 1) :
    StrictMonoOn ρ (Ici 1) := by
  have hstep_all : ∀ k : ℕ,
      (∀ τ ∈ Ico (k : ℝ) ((k : ℝ) + 1), 0 < ρ τ) ∧
      (∀ τ ∈ Ico (k : ℝ) ((k : ℝ) + 1), ρ τ < ρ ((k : ℝ) + 1)) ∧
      StrictMonoOn ρ (Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) := by
    intro k
    induction k with
    | zero =>
        have hp0 : ∀ τ ∈ Ico ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1), 0 < ρ τ := by
          simpa using hpos
        have hl0 : ∀ τ ∈ Ico ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1),
            ρ τ < ρ (((0 : ℕ) : ℝ) + 1) := by
          simpa using hlt
        exact ⟨hp0, hl0, strictMonoOn_step_unitDelay ha hcont hderiv hsub hp0 hl0⟩
    | succ m ih =>
        obtain ⟨hpm, hlm, hsm⟩ := ih
        have hρ1_pos : 0 < ρ ((m : ℝ) + 1) :=
          lt_trans (hpm (m : ℝ) ⟨le_rfl, by linarith⟩) (hlm (m : ℝ) ⟨le_rfl, by linarith⟩)
        have hpm1 : ∀ τ ∈ Ico ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1), 0 < ρ τ := by
          intro τ hτ
          push_cast at hτ
          rcases eq_or_lt_of_le hτ.1 with rfl | hgt
          · exact hρ1_pos
          · exact lt_trans hρ1_pos
              (hsm ⟨le_rfl, by linarith⟩ ⟨hgt.le, by linarith [hτ.2]⟩ hgt)
        have hlm1 : ∀ τ ∈ Ico ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1),
            ρ τ < ρ (((m + 1 : ℕ) : ℝ) + 1) := by
          intro τ hτ
          push_cast at hτ ⊢
          have h1 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
          rw [h1] at hτ ⊢
          exact hsm ⟨hτ.1, hτ.2.le⟩ ⟨by linarith, le_rfl⟩ hτ.2
        exact ⟨hpm1, hlm1, strictMonoOn_step_unitDelay ha hcont hderiv hsub hpm1 hlm1⟩
  have hmono_nat : ∀ n : ℕ, StrictMonoOn ρ (Icc (1 : ℝ) ((n : ℝ) + 2)) := by
    intro n
    induction n with
    | zero => simpa using (hstep_all 0).2.2
    | succ m ih =>
        intro x hx y hy hxy
        have hsm_next := (hstep_all (m + 1)).2.2
        push_cast at hsm_next hx hy
        have hmid_eq : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
        have htop_eq : (m : ℝ) + 1 + 2 = (m : ℝ) + 3 := by ring
        rw [hmid_eq, htop_eq] at hsm_next
        rw [htop_eq] at hx hy
        by_cases hy_le : y ≤ (m : ℝ) + 2
        · exact ih ⟨hx.1, hxy.le.trans hy_le⟩ ⟨hy.1, hy_le⟩ hxy
        · push Not at hy_le
          by_cases hx_ge : (m : ℝ) + 2 ≤ x
          · exact hsm_next ⟨hx_ge, hx.2⟩ ⟨hy_le.le, hy.2⟩ hxy
          · push Not at hx_ge
            exact lt_trans (ih ⟨hx.1, hx_ge.le⟩ ⟨by linarith, le_rfl⟩ hx_ge)
              (hsm_next ⟨le_rfl, by linarith⟩ ⟨hy_le.le, hy.2⟩ hy_le)
  intro x hx y hy hxy
  let n := Nat.floor y
  have hy_le : y ≤ (n : ℝ) + 2 := by
    have := Nat.lt_floor_add_one y
    linarith
  exact hmono_nat n ⟨mem_Ici.mp hx, hxy.le.trans hy_le⟩ ⟨mem_Ici.mp hy, hy_le⟩ hxy

/-- Linear divergence in the critical case $a = 1$: if $\rho$ is continuous on $[0, \infty)$ with
right derivative $\dot{\rho}(\tau) \ge \rho(\tau) - \rho(\tau - 1)$ on $[1, \infty)$ and
$0 < \rho(\tau) < \rho(1)$ for all $\tau \in [0, 1)$, then there exists a positive slope $c_* > 0$
such that $\rho(\tau) \ge \rho(2) + c_* (\tau - 2)$ for all $\tau \ge 2$. -/
theorem linear_lower_bound_of_unitDelay_one {ρ ρ' : ℝ → ℝ}
    (hcont : ContinuousOn ρ (Ici 0))
    (hderiv : ∀ τ ≥ 1, HasDerivWithinAt ρ (ρ' τ) (Ici τ) τ)
    (hsub : ∀ τ ≥ 1, ρ τ - ρ (τ - 1) ≤ ρ' τ)
    (hpos : ∀ τ ∈ Ico (0 : ℝ) 1, 0 < ρ τ)
    (hlt : ∀ τ ∈ Ico (0 : ℝ) 1, ρ τ < ρ 1) :
    ∃ cStar > 0, ∀ τ ≥ 2, ρ 2 + cStar * (τ - 2) ≤ ρ τ := by
  have hsm : StrictMonoOn ρ (Ici 1) :=
    strictMonoOn_of_unitDelay_subsolution le_rfl hcont hderiv
      (fun τ hτ ↦ by simpa using hsub τ hτ) hpos hlt
  have hint : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → IntervalIntegrable ρ volume u v := fun u v hu hv ↦ by
    refine (hcont.mono fun x hx ↦ mem_Ici.mpr ?_).intervalIntegrable
    rcases le_total u v with huv | hvu
    · rw [uIcc_of_le huv] at hx; linarith [hx.1]
    · rw [uIcc_of_ge hvu] at hx; linarith [hx.1]
  let F : ℝ → ℝ := fun x ↦ ∫ s in (1 : ℝ)..x, ρ s
  have hF_deriv : ∀ x > 0, HasDerivAt F (ρ x) x := fun x hx ↦ by
    have hmeas : StronglyMeasurableAtFilter ρ (𝓝 x) volume :=
      (hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx
    exact intervalIntegral.integral_hasDerivAt_right
      (hint 1 x zero_le_one hx.le) hmeas (hcont.continuousAt (Ici_mem_nhds hx))
  let cStar : ℝ := ρ 2 - (F 2 - F 1)
  have hcStar_pos : 0 < cStar := by
    have hF1 : F 1 = 0 := by simp [F]
    have h_upper1 : ∫ s in (1 : ℝ)..(3 / 2 : ℝ), ρ s ≤ (1 / 2 : ℝ) * ρ (3 / 2) := by
      have hle : ∀ s ∈ Icc (1 : ℝ) (3 / 2), ρ s ≤ ρ (3 / 2) := fun s hs ↦
        hsm.monotoneOn (mem_Ici.mpr hs.1) (mem_Ici.mpr (by norm_num)) hs.2
      have hb := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 3 / 2)
        (hint 1 (3 / 2) zero_le_one (by norm_num)) intervalIntegrable_const hle
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hb
      linarith
    have h_upper2 : ∫ s in (3 / 2 : ℝ)..2, ρ s ≤ (1 / 2 : ℝ) * ρ 2 := by
      have hle : ∀ s ∈ Icc (3 / 2 : ℝ) 2, ρ s ≤ ρ 2 := fun s hs ↦
        hsm.monotoneOn (mem_Ici.mpr (by linarith [hs.1])) (mem_Ici.mpr (by norm_num)) hs.2
      have hb := intervalIntegral.integral_mono_on (by norm_num : (3 / 2 : ℝ) ≤ 2)
        (hint (3 / 2) 2 (by norm_num) (by norm_num)) intervalIntegrable_const hle
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hb
      linarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint 1 (3 / 2) zero_le_one (by norm_num)) (hint (3 / 2) 2 (by norm_num) (by norm_num))
    have hlt_half : ρ (3 / 2) < ρ 2 :=
      hsm (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by norm_num)) (by norm_num)
    dsimp [cStar, F] at hF1 ⊢
    linarith
  let J : ℝ → ℝ := fun t ↦ ρ t - (F t - F (t - 1))
  have hJ_cont : ContinuousOn J (Ici 2) := by
    have hFc : ContinuousOn F (Ioi 0) :=
      fun x hx ↦ (hF_deriv x hx).continuousAt.continuousWithinAt
    have hF1c : ContinuousOn F (Ici 2) :=
      hFc.mono fun x hx ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hx])
    have hF2c : ContinuousOn (fun t ↦ F (t - 1)) (Ici 2) :=
      hFc.comp (continuousOn_id.sub continuousOn_const) fun x hx ↦ by
        simp only [mem_Ioi]
        linarith [mem_Ici.mp hx]
    exact (hcont.mono fun x hx ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hx])).sub (hF1c.sub hF2c)
  have hJ_mono : MonotoneOn J (Ici 2) := by
    refine monotoneOn_Ici_of_deriv_right_nonneg
      (g' := fun t ↦ ρ' t - (ρ t - ρ (t - 1))) hJ_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hdF1 : HasDerivWithinAt F (ρ t) (Ici t) t :=
        (hF_deriv t (by linarith)).hasDerivWithinAt
      have hd_sub : HasDerivAt (fun x : ℝ ↦ x - 1) 1 t := by
        simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
      have hdF2_at := HasDerivAt.scomp t (hF_deriv (t - 1) (by linarith)) hd_sub
      have hdF2 : HasDerivWithinAt (fun x ↦ F (x - 1)) (ρ (t - 1)) (Ici t) t :=
        ((hdF2_at.congr_deriv (one_smul ℝ _)).hasDerivWithinAt).congr (fun _ _ ↦ rfl) rfl
      have hdρ : HasDerivWithinAt ρ (ρ' t) (Ici t) t := hderiv t (by linarith)
      exact (hdρ.sub (hdF1.sub hdF2)).congr (fun _ _ ↦ rfl) rfl
    · linarith [hsub t (by linarith)]
  have hslope_ge : ∀ t ≥ 2, cStar ≤ ρ' t := by
    intro t ht
    have hJt : J 2 ≤ J t := hJ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have hF_diff : F t - F (t - 1) = ∫ s in (t - 1)..t, ρ s := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hint 1 (t - 1) zero_le_one (by linarith)) (hint (t - 1) t (by linarith) (by linarith))
      dsimp [F]
      linarith
    have h_int_ge : ρ (t - 1) ≤ ∫ s in (t - 1)..t, ρ s := by
      have hle : ∀ s ∈ Icc (t - 1) t, ρ (t - 1) ≤ ρ s := fun s hs ↦
        hsm.monotoneOn (mem_Ici.mpr (by linarith [hs.1])) (mem_Ici.mpr (by linarith [hs.1])) hs.1
      have hb := intervalIntegral.integral_mono_on (by linarith : t - 1 ≤ t)
        intervalIntegrable_const (hint (t - 1) t (by linarith) (by linarith)) hle
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hb
      linarith
    have hsub_t := hsub t (by linarith)
    have h21 : F ((2 : ℝ) - 1) = F 1 := by norm_num
    dsimp [J, cStar] at hJt
    linarith
  let G : ℝ → ℝ := fun t ↦ ρ t - cStar * (t - 2)
  have hG_cont : ContinuousOn G (Ici 2) :=
    (hcont.mono fun x hx ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hx])).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hG_mono : MonotoneOn G (Ici 2) := by
    refine monotoneOn_Ici_of_deriv_right_nonneg (g' := fun t ↦ ρ' t - cStar)
      hG_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hdρ : HasDerivWithinAt ρ (ρ' t) (Ici t) t := hderiv t (by linarith)
      have hdlin : HasDerivWithinAt (fun x ↦ cStar * (x - 2)) cStar (Ici t) t := by
        simpa using (((hasDerivAt_id t).sub_const 2).const_mul cStar).hasDerivWithinAt
      exact (hdρ.sub hdlin).congr (fun _ _ ↦ rfl) rfl
    · linarith [hslope_ge t ht]
  refine ⟨cStar, hcStar_pos, fun τ hτ ↦ ?_⟩
  have hG := hG_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hτ) hτ
  dsimp [G] at hG
  linarith

/-- Exponential divergence in the supercritical case $a > 1$: if $\rho$ is continuous on
$[0, \infty)$ with right derivative $\dot{\rho}(\tau) \ge a \rho(\tau) - \rho(\tau - 1)$ on
$[1, \infty)$ and $0 < \rho(\tau) < \rho(1)$ for all $\tau \in [0, 1)$, then
$\rho(2) > 0$ and $\rho(\tau) \ge \rho(2) e^{(a - 1)(\tau - 2)}$ for all $\tau \ge 2$. -/
theorem exp_lower_bound_of_unitDelay_gt_one {a : ℝ} (ha : 1 < a) {ρ ρ' : ℝ → ℝ}
    (hcont : ContinuousOn ρ (Ici 0))
    (hderiv : ∀ τ ≥ 1, HasDerivWithinAt ρ (ρ' τ) (Ici τ) τ)
    (hsub : ∀ τ ≥ 1, a * ρ τ - ρ (τ - 1) ≤ ρ' τ)
    (hpos : ∀ τ ∈ Ico (0 : ℝ) 1, 0 < ρ τ)
    (hlt : ∀ τ ∈ Ico (0 : ℝ) 1, ρ τ < ρ 1) :
    0 < ρ 2 ∧ ∀ τ ≥ 2, ρ 2 * Real.exp ((a - 1) * (τ - 2)) ≤ ρ τ := by
  have hsm : StrictMonoOn ρ (Ici 1) :=
    strictMonoOn_of_unitDelay_subsolution ha.le hcont hderiv hsub hpos hlt
  have hρ1_pos : 0 < ρ 1 := lt_trans (hpos 0 ⟨le_rfl, zero_lt_one⟩) (hlt 0 ⟨le_rfl, zero_lt_one⟩)
  have hρ2_pos : 0 < ρ 2 :=
    lt_trans hρ1_pos (hsm (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by norm_num)) one_lt_two)
  refine ⟨hρ2_pos, fun τ hτ ↦ ?_⟩
  let H : ℝ → ℝ := fun t ↦ Real.exp (-(a - 1) * (t - 2)) * ρ t
  have hH_cont : ContinuousOn H (Ici 2) :=
    (by fun_prop : Continuous fun t ↦ Real.exp (-(a - 1) * (t - 2))).continuousOn.mul
      (hcont.mono fun x hx ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hx]))
  have hH_mono : MonotoneOn H (Ici 2) := by
    refine monotoneOn_Ici_of_deriv_right_nonneg
      (g' := fun t ↦ -(a - 1) * Real.exp (-(a - 1) * (t - 2)) * ρ t +
        Real.exp (-(a - 1) * (t - 2)) * ρ' t)
      hH_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hd_exp : HasDerivWithinAt (fun x ↦ Real.exp (-(a - 1) * (x - 2)))
          (-(a - 1) * Real.exp (-(a - 1) * (t - 2))) (Ici t) t := by
        have hlin : HasDerivAt (fun x : ℝ ↦ -(a - 1) * (x - 2)) (-(a - 1)) t := by
          simpa using ((hasDerivAt_id t).sub_const 2).const_mul (-(a - 1))
        simpa [mul_comm] using hlin.exp.hasDerivWithinAt
      have hd_ρ : HasDerivWithinAt ρ (ρ' t) (Ici t) t := hderiv t (by linarith)
      exact (hd_exp.mul hd_ρ).congr (fun _ _ ↦ rfl) rfl
    · have hprev_le : ρ (t - 1) ≤ ρ t :=
        hsm.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) (by linarith)
      have hsub_t := hsub t (by linarith)
      have hdiff_nonneg : 0 ≤ ρ' t - (a - 1) * ρ t := by linarith
      have hexp_pos : 0 < Real.exp (-(a - 1) * (t - 2)) := Real.exp_pos _
      have heq : -(a - 1) * Real.exp (-(a - 1) * (t - 2)) * ρ t +
          Real.exp (-(a - 1) * (t - 2)) * ρ' t =
          Real.exp (-(a - 1) * (t - 2)) * (ρ' t - (a - 1) * ρ t) := by ring
      rw [heq]
      exact mul_nonneg hexp_pos.le hdiff_nonneg
  have hH := hH_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hτ) hτ
  dsimp [H] at hH
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hH
  calc
    ρ 2 * Real.exp ((a - 1) * (τ - 2))
        ≤ (Real.exp (-(a - 1) * (τ - 2)) * ρ τ) * Real.exp ((a - 1) * (τ - 2)) :=
          mul_le_mul_of_nonneg_right hH (Real.exp_pos _).le
    _ = ρ τ * (Real.exp (-(a - 1) * (τ - 2)) * Real.exp ((a - 1) * (τ - 2))) := by ring
    _ = ρ τ := by
      rw [← Real.exp_add]
      have : -(a - 1) * (τ - 2) + (a - 1) * (τ - 2) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]

end Comparison

/-! ### 4. Angular Delay Rescaling and Critical Angle -/

section CriticalAngle

/-- Exponential rescaling rate
$$c(\alpha) = \frac{\ln((2\pi + \alpha) / \sin(\alpha))}{2\pi + \alpha}$$
for the angular delay equation with angle $\alpha$. -/
def angleDelayExpRate (α : ℝ) : ℝ :=
  Real.log ((2 * Real.pi + α) / Real.sin α) / (2 * Real.pi + α)

/-- Definitional unfolding of `ODE.angleDelayExpRate`. -/
theorem angleDelayExpRate_def (α : ℝ) :
    angleDelayExpRate α = Real.log ((2 * Real.pi + α) / Real.sin α) / (2 * Real.pi + α) :=
  rfl

/-- Rescaled unit-delay parameter
$$a(\alpha) = (2\pi + \alpha)\frac{\cos(\alpha)}{\sin(\alpha)}
  - \ln\!\left(\frac{2\pi + \alpha}{\sin(\alpha)}\right).$$ -/
def angleDelayRescaledParam (α : ℝ) : ℝ :=
  (2 * Real.pi + α) * (Real.cos α / Real.sin α) - Real.log ((2 * Real.pi + α) / Real.sin α)

/-- Definitional unfolding of `ODE.angleDelayRescaledParam`. -/
theorem angleDelayRescaledParam_def (α : ℝ) :
    angleDelayRescaledParam α =
      (2 * Real.pi + α) * (Real.cos α / Real.sin α) -
        Real.log ((2 * Real.pi + α) / Real.sin α) :=
  rfl

private lemma hasDerivAt_angleDelayRescaledParam {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt angleDelayRescaledParam
      (-((2 * Real.pi + α) / Real.sin α ^ 2) +
        2 * Real.cos α / Real.sin α - 1 / (2 * Real.pi + α)) α := by
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hsin_ne : Real.sin α ≠ 0 := hsin_pos.ne'
  have h2pi_pos : 0 < 2 * Real.pi + α := by linarith [hα.1, Real.pi_pos]
  have h2pi_ne : 2 * Real.pi + α ≠ 0 := h2pi_pos.ne'
  have hd_2pi : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi + x) 1 α := by
    simpa using (hasDerivAt_id α).const_add (2 * Real.pi)
  have hd_cot : HasDerivAt (fun x : ℝ ↦ Real.cos x / Real.sin x)
      (-1 / Real.sin α ^ 2) α := by
    have hdiv := (Real.hasDerivAt_cos α).div (Real.hasDerivAt_sin α) hsin_ne
    refine hdiv.congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq α
    field_simp [hsin_ne]
    linarith
  have hd_term1 := hd_2pi.mul hd_cot
  have hd_quot : HasDerivAt (fun x : ℝ ↦ (2 * Real.pi + x) / Real.sin x)
      ((Real.sin α - (2 * Real.pi + α) * Real.cos α) / Real.sin α ^ 2) α := by
    refine (hd_2pi.div (Real.hasDerivAt_sin α) hsin_ne).congr_deriv ?_
    ring
  have hquot_ne : (2 * Real.pi + α) / Real.sin α ≠ 0 := (div_pos h2pi_pos hsin_pos).ne'
  have hd_log := hd_quot.log hquot_ne
  have hd_diff := hd_term1.sub hd_log
  refine hd_diff.congr_deriv ?_
  field_simp [hsin_ne, h2pi_ne]
  ring

/-- The rescaled parameter $\alpha \mapsto a(\alpha)$ is strictly decreasing on $(0, \pi/2)$. -/
theorem strictAntiOn_angleDelayRescaledParam :
    StrictAntiOn angleDelayRescaledParam (Ioo 0 (Real.pi / 2)) := by
  have hcont : ContinuousOn angleDelayRescaledParam (Ioo 0 (Real.pi / 2)) :=
    fun x hx ↦ (hasDerivAt_angleDelayRescaledParam hx).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2)) hcont fun α hα ↦ ?_
  rw [interior_Ioo] at hα
  rw [(hasDerivAt_angleDelayRescaledParam hα).deriv]
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have h2pi_pos : 0 < 2 * Real.pi + α := by linarith [hα.1, Real.pi_pos]
  -- Notice 2 * sin α * cos α ≤ sin² α + cos² α = 1 ≤ 2π < 2π + α
  have h_amgm : 2 * Real.sin α * Real.cos α ≤ 1 := by
    have hsq : 0 ≤ (Real.sin α - Real.cos α) ^ 2 := sq_nonneg _
    nlinarith [Real.sin_sq_add_cos_sq α]
  have h2pi_gt_one : 1 < 2 * Real.pi + α := by linarith [Real.pi_gt_three, hα.1]
  have h_num_neg : -(2 * Real.pi + α) + 2 * Real.sin α * Real.cos α < 0 := by linarith
  have h_frac_neg : -((2 * Real.pi + α) / Real.sin α ^ 2) + 2 * Real.cos α / Real.sin α < 0 := by
    have heq : -((2 * Real.pi + α) / Real.sin α ^ 2) + 2 * Real.cos α / Real.sin α =
        (-(2 * Real.pi + α) + 2 * Real.sin α * Real.cos α) / Real.sin α ^ 2 := by
      have hs : Real.sin α ≠ 0 := hsin_pos.ne'
      calc -((2 * Real.pi + α) / Real.sin α ^ 2) + 2 * Real.cos α / Real.sin α
          = -((2 * Real.pi + α) / Real.sin α ^ 2) +
              (2 * Real.sin α * Real.cos α) / Real.sin α ^ 2 := by
            congr 1
            rw [sq, mul_comm (2 : ℝ) (Real.sin α), mul_assoc,
              mul_div_mul_left _ _ hs, mul_comm]
        _ = (-(2 * Real.pi + α) + 2 * Real.sin α * Real.cos α) / Real.sin α ^ 2 := by ring
    rw [heq]
    exact div_neg_of_neg_of_pos h_num_neg (sq_pos_of_pos hsin_pos)
  have h_inv_pos : 0 < 1 / (2 * Real.pi + α) := div_pos one_pos h2pi_pos
  linarith

private lemma one_lt_angleDelayRescaledParam_pi_div_three :
    1 < angleDelayRescaledParam (Real.pi / 3) := by
  rw [angleDelayRescaledParam_def]
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_lt : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq3_gt : 1.7320 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  set x : ℝ := (2 * Real.pi + Real.pi / 3) * ((1 / 2 : ℝ) / (Real.sqrt 3 / 2))
  have hx_eq : (2 * Real.pi + Real.pi / 3) / (Real.sqrt 3 / 2) = 2 * x := by
    dsimp [x]
    field_simp [hsq3_pos.ne']
  rw [hx_eq]
  have hx_simp : x = 7 * Real.pi / (3 * Real.sqrt 3) := by
    dsimp [x]
    field_simp [hsq3_pos.ne']
    ring
  have hx_gt : (4.2 : ℝ) < x := by
    rw [hx_simp, lt_div_iff₀ (by positivity)]
    nlinarith
  have hx_lt : x < (4.3 : ℝ) := by
    rw [hx_simp, div_lt_iff₀ (by positivity)]
    nlinarith
  -- Show log(2 * x) < x - 1 by showing 2 * x < exp(x - 1)
  suffices hlog : Real.log (2 * x) < x - 1 by linarith
  rw [Real.log_lt_iff_lt_exp (by linarith)]
  have h_taylor := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ x - 1) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h_taylor
  have h_poly : (8.6 : ℝ) < 1 + (x - 1) + (x - 1) ^ 2 / 2 + (x - 1) ^ 3 / 6 := by
    nlinarith
  linarith

private lemma angleDelayRescaledParam_lt_one_near_pi_div_two :
    angleDelayRescaledParam (Real.pi / 2 - 1 / 10) < 1 := by
  rw [angleDelayRescaledParam_def]
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (3.15 : ℝ) := lt_trans Real.pi_lt_d4 (by norm_num)
  have hsin_le : Real.sin (1 / 10 : ℝ) ≤ 1 / 10 := Real.sin_le (by norm_num)
  have hsin_nonneg : 0 ≤ Real.sin (1 / 10 : ℝ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
  have hcos_ge : (9 / 10 : ℝ) < Real.cos (1 / 10 : ℝ) := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := (1 / 10 : ℝ))
    linarith
  have hcos_le : Real.cos (1 / 10 : ℝ) ≤ 1 := Real.cos_le_one _
  have h2pi_pos : 0 < 2 * Real.pi + (Real.pi / 2 - 1 / 10) := by linarith
  have h2pi_lt : 2 * Real.pi + (Real.pi / 2 - 1 / 10) < 8 := by linarith
  have hcot_lt : (2 * Real.pi + (Real.pi / 2 - 1 / 10)) *
      (Real.sin (1 / 10 : ℝ) / Real.cos (1 / 10 : ℝ)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  have hquot_gt_one : 1 < (2 * Real.pi + (Real.pi / 2 - 1 / 10)) / Real.cos (1 / 10 : ℝ) := by
    rw [one_lt_div (by linarith)]
    linarith
  have hlog_pos : 0 < Real.log ((2 * Real.pi + (Real.pi / 2 - 1 / 10)) / Real.cos (1 / 10 : ℝ)) :=
    Real.log_pos hquot_gt_one
  linarith

/-- There exists a unique critical angle $\bar{\alpha} \in (0, \pi/2)$ solving
$a(\bar{\alpha}) = 1$. -/
theorem existsUnique_criticalDelayAngle :
    ∃! α : ℝ, α ∈ Ioo 0 (Real.pi / 2) ∧ angleDelayRescaledParam α = 1 := by
  let α₁ : ℝ := Real.pi / 3
  let α₂ : ℝ := Real.pi / 2 - 1 / 10
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hα₁_lt_α₂ : α₁ < α₂ := by dsimp [α₁, α₂]; linarith
  have hsub_Ioo : Icc α₁ α₂ ⊆ Ioo 0 (Real.pi / 2) := fun x hx ↦ by
    dsimp [α₁, α₂] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont_Ioo : ContinuousOn angleDelayRescaledParam (Ioo 0 (Real.pi / 2)) :=
    fun x hx ↦ (hasDerivAt_angleDelayRescaledParam hx).continuousAt.continuousWithinAt
  have hivt : (1 : ℝ) ∈ angleDelayRescaledParam '' Icc α₁ α₂ :=
    intermediate_value_Icc' hα₁_lt_α₂.le (hcont_Ioo.mono hsub_Ioo)
      ⟨angleDelayRescaledParam_lt_one_near_pi_div_two.le,
        one_lt_angleDelayRescaledParam_pi_div_three.le⟩
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := hivt
  have hα₀_Ioo : α₀ ∈ Ioo 0 (Real.pi / 2) := hsub_Ioo hα₀_mem
  refine ⟨α₀, ⟨hα₀_Ioo, hα₀_eq⟩, fun y ⟨hy_Ioo, hy_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y α₀ with hlt | rfl | hgt
  · have := strictAntiOn_angleDelayRescaledParam hy_Ioo hα₀_Ioo hlt
    linarith
  · rfl
  · have := strictAntiOn_angleDelayRescaledParam hα₀_Ioo hy_Ioo hgt
    linarith

/-- The unique critical angle $\bar{\alpha} \in (0, \pi/2)$ satisfying
$a(\bar{\alpha}) = 1$. -/
def criticalDelayAngle : ℝ :=
  existsUnique_criticalDelayAngle.choose

/-- Unfolding identity for `ODE.criticalDelayAngle`. -/
theorem criticalDelayAngle_def :
    criticalDelayAngle = existsUnique_criticalDelayAngle.choose :=
  rfl

/-- The critical angle $\bar{\alpha}$ lies in the open interval $(0, \pi/2)$. -/
theorem criticalDelayAngle_mem_Ioo :
    criticalDelayAngle ∈ Ioo 0 (Real.pi / 2) :=
  existsUnique_criticalDelayAngle.choose_spec.1.1

/-- The critical angle $\bar{\alpha}$ satisfies $a(\bar{\alpha}) = 1$. -/
@[simp, grind =]
theorem criticalDelayAngle_spec :
    angleDelayRescaledParam criticalDelayAngle = 1 :=
  existsUnique_criticalDelayAngle.choose_spec.1.2

/-- Lower and upper bounds $\pi / 3 < \bar{\alpha} < \pi / 2 - 1 / 10$. -/
theorem pi_div_three_lt_criticalDelayAngle :
    Real.pi / 3 < criticalDelayAngle ∧ criticalDelayAngle < Real.pi / 2 - 1 / 10 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1_mem : Real.pi / 3 ∈ Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith⟩
  have h2_mem : Real.pi / 2 - 1 / 10 ∈ Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  constructor
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have := one_lt_angleDelayRescaledParam_pi_div_three
      rw [← heq, criticalDelayAngle_spec] at this
      exact lt_irrefl 1 this
    · have := strictAntiOn_angleDelayRescaledParam criticalDelayAngle_mem_Ioo h1_mem hlt
      linarith [criticalDelayAngle_spec, one_lt_angleDelayRescaledParam_pi_div_three]
  · by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have := angleDelayRescaledParam_lt_one_near_pi_div_two
      rw [heq, criticalDelayAngle_spec] at this
      exact lt_irrefl 1 this
    · have := strictAntiOn_angleDelayRescaledParam h2_mem criticalDelayAngle_mem_Ioo hgt
      linarith [criticalDelayAngle_spec, angleDelayRescaledParam_lt_one_near_pi_div_two]

/-- The critical speed ratio $\bar{\sigma} = 1 / \cos(\bar{\alpha})$. -/
def criticalDelayRatio : ℝ :=
  1 / Real.cos criticalDelayAngle

/-- Definitional unfolding of `ODE.criticalDelayRatio`. -/
theorem criticalDelayRatio_def :
    criticalDelayRatio = 1 / Real.cos criticalDelayAngle :=
  rfl

/-- Strict inequality $2 < \bar{\sigma}$ (and hence $\frac{1 + \sqrt{5}}{2} < \bar{\sigma}$). -/
theorem two_lt_criticalDelayRatio :
    2 < criticalDelayRatio := by
  rw [criticalDelayRatio_def]
  have hα_Ioo := criticalDelayAngle_mem_Ioo
  have hcos_pos : 0 < Real.cos criticalDelayAngle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_Ioo.1, Real.pi_pos], hα_Ioo.2⟩
  have hcos_lt : Real.cos criticalDelayAngle < Real.cos (Real.pi / 3) :=
    Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨hα_Ioo.1.le, by linarith [hα_Ioo.2, Real.pi_pos]⟩ pi_div_three_lt_criticalDelayAngle.1
  rw [Real.cos_pi_div_three] at hcos_lt
  rw [lt_div_iff₀ hcos_pos]
  linarith

/-- The critical exponential growth rate
$$\bar{c} = \frac{\cos(\bar{\alpha})}{\sin(\bar{\alpha})} - \frac{1}{2\pi + \bar{\alpha}}
  = \frac{\ln((2\pi + \bar{\alpha}) / \sin(\bar{\alpha}))}{2\pi + \bar{\alpha}}.$$ -/
def criticalDelayGrowthRate : ℝ :=
  angleDelayExpRate criticalDelayAngle

/-- Definitional unfolding of `ODE.criticalDelayGrowthRate`. -/
theorem criticalDelayGrowthRate_def :
    criticalDelayGrowthRate = angleDelayExpRate criticalDelayAngle :=
  rfl

/-- Equivalent cotangent identity
$\bar{c} = \cot(\bar{\alpha}) - \frac{1}{2\pi + \bar{\alpha}}$ and strict positivity
$0 < \bar{c}$. -/
theorem criticalDelayGrowthRate_pos :
    criticalDelayGrowthRate =
      Real.cos criticalDelayAngle / Real.sin criticalDelayAngle -
        1 / (2 * Real.pi + criticalDelayAngle) ∧
      0 < criticalDelayGrowthRate := by
  have hIoo := criticalDelayAngle_mem_Ioo
  have hsin_pos : 0 < Real.sin criticalDelayAngle :=
    Real.sin_pos_of_pos_of_lt_pi hIoo.1 (by linarith [hIoo.2, Real.pi_pos])
  have hsin_le : Real.sin criticalDelayAngle ≤ 1 := Real.sin_le_one _
  have h2pi_pos : 0 < 2 * Real.pi + criticalDelayAngle := by linarith [hIoo.1, Real.pi_pos]
  have hspec := criticalDelayAngle_spec
  rw [angleDelayRescaledParam_def] at hspec
  have hlog_eq : Real.log ((2 * Real.pi + criticalDelayAngle) / Real.sin criticalDelayAngle) =
      (2 * Real.pi + criticalDelayAngle) *
        (Real.cos criticalDelayAngle / Real.sin criticalDelayAngle) - 1 := by
    linarith
  constructor
  · rw [criticalDelayGrowthRate_def, angleDelayExpRate_def, hlog_eq]
    field_simp [h2pi_pos.ne']
  · rw [criticalDelayGrowthRate_def, angleDelayExpRate_def]
    refine div_pos (Real.log_pos ?_) h2pi_pos
    rw [one_lt_div hsin_pos]
    linarith [Real.pi_gt_three, hIoo.1]

/-- The angular delay Green kernel
$$G_\alpha(\phi) = e^{c(\alpha) \phi}\, g_{a(\alpha)}\!\left(\frac{\phi}{2\pi + \alpha}\right)$$
for $\alpha \in (0, \pi/2)$ and $\phi \in \mathbb{R}$. -/
def angleDelayGreenKernel (α φ : ℝ) : ℝ :=
  Real.exp (angleDelayExpRate α * φ) *
    retardedGreenKernel (angleDelayRescaledParam α) (φ / (2 * Real.pi + α))

/-- Definitional unfolding of `ODE.angleDelayGreenKernel`. -/
theorem angleDelayGreenKernel_def (α φ : ℝ) :
    angleDelayGreenKernel α φ =
      Real.exp (angleDelayExpRate α * φ) *
        retardedGreenKernel (angleDelayRescaledParam α) (φ / (2 * Real.pi + α)) :=
  rfl

end CriticalAngle

end ODE

