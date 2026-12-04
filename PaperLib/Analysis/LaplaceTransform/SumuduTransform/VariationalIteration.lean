module

public import PaperLib.Analysis.LaplaceTransform.SumuduTransform.Calculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sumudu Variational Iteration Method (STM) for Higher-Order Initial-Value Problems

Develops the Sumudu variational iteration method (STM) for $n$-th order nonlinear, delayed, and
integro-differential initial-value problems in a real Banach space `E`:
the Sumudu VIM correction functional `PaperLib.SumuduTransform.sumuduVIMFunctional`, stationary
Lagrange multiplier identification in both restricted (`-u^n`) and variable-coefficient
(`-u^n / (1 + \alpha u^n)`) forms, the initial Taylor polynomial
`PaperLib.SumuduTransform.sumuduInitPoly`, the explicit STM operator
`PaperLib.SumuduTransform.sumuduSTMStep` and iteration sequence
`PaperLib.SumuduTransform.sumuduSTMIter`, Sumudu-domain operational identities for
`PaperLib.SumuduTransform.sumuduInitPoly` and `PaperLib.SumuduTransform.sumuduSTMStep`,
fixed-point equivalence with higher-order initial-value problems on $[0, \infty)$ and $\mathbb{R}$,
and concrete pantograph delay-differential and initial-value sharpness examples.

## Main declarations

- `PaperLib.SumuduTransform.sumuduVIMFunctional`,
  `PaperLib.SumuduTransform.sumuduVIMFunctional_def`,
  `PaperLib.SumuduTransform.sumuduVIMFunctional_apply`:
  the $n$-th order Sumudu variational iteration correction functional.
- `PaperLib.SumuduTransform.sumuduVIM_lagrange_multiplier_iff`,
  `PaperLib.SumuduTransform.sumuduVIMFunctional_neg_pow`,
  `PaperLib.SumuduTransform.sumuduVIM_varCoeff_lagrange_multiplier_iff`:
  stationary Lagrange multiplier characterization $\varphi(u) = -u^n$, simplified VIM update, and
  variable-coefficient multiplier $\varphi(u) = -u^n / (1 + \alpha u^n)$.
- `PaperLib.SumuduTransform.sumuduInitPoly`, `PaperLib.SumuduTransform.sumuduInitPoly_def`,
  `PaperLib.SumuduTransform.sumuduInitPoly_apply`, `PaperLib.SumuduTransform.sumuduSTMStep`,
  `PaperLib.SumuduTransform.sumuduSTMStep_def`, `PaperLib.SumuduTransform.sumuduSTMStep_apply`,
  `PaperLib.SumuduTransform.sumuduSTMIter`, `PaperLib.SumuduTransform.sumuduSTMIter_def`,
  `PaperLib.SumuduTransform.sumuduSTMIter_zero`, `PaperLib.SumuduTransform.sumuduSTMIter_succ`,
  `PaperLib.SumuduTransform.sumuduSTMIter_apply_zero`,
  `PaperLib.SumuduTransform.sumuduSTMIter_apply_succ`:
  initial Taylor polynomial, explicit STM step operator, and Picard-type STM iteration sequence.
- `PaperLib.SumuduTransform.sumuduIntegrableAt_sumuduInitPoly`,
  `PaperLib.SumuduTransform.sumuduTransform_sumuduInitPoly`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_sumuduSTMStep`,
  `PaperLib.SumuduTransform.sumuduTransform_sumuduSTMStep`:
  Sumudu integrability and transform evaluation of `PaperLib.SumuduTransform.sumuduInitPoly` and
  `PaperLib.SumuduTransform.sumuduSTMStep`.
- `PaperLib.SumuduTransform.contDiff_sumuduInitPoly`,
  `PaperLib.SumuduTransform.iteratedDeriv_sumuduInitPoly_of_le`,
  `PaperLib.SumuduTransform.iteratedDeriv_sumuduInitPoly_zero`,
  `PaperLib.SumuduTransform.contDiff_sumuduSTMStep`,
  `PaperLib.SumuduTransform.iteratedDeriv_sumuduSTMStep_self`,
  `PaperLib.SumuduTransform.iteratedDeriv_sumuduSTMStep_zero`:
  $C^n$ regularity and iterated derivative identities for `PaperLib.SumuduTransform.sumuduInitPoly`
  and `PaperLib.SumuduTransform.sumuduSTMStep`.
- `PaperLib.SumuduTransform.IsHigherOrderIVPSolOn`,
  `PaperLib.SumuduTransform.isHigherOrderIVPSolOn_def`,
  `PaperLib.SumuduTransform.isHigherOrderIVPSolOn_iff`,
  `PaperLib.SumuduTransform.IsHigherOrderIVPSolOn.contDiff`,
  `PaperLib.SumuduTransform.IsHigherOrderIVPSolOn.iteratedDeriv_eq`,
  `PaperLib.SumuduTransform.IsHigherOrderIVPSolOn.iteratedDeriv_zero`,
  `PaperLib.SumuduTransform.sumuduSTMStep_eq_iff_isHigherOrderIVPSolOn`,
  `PaperLib.SumuduTransform.sumuduSTMStep_eq_iff_isHigherOrderIVPSol`:
  higher-order initial-value problem predicate on $[0, \infty)$ and global/half-line fixed-point
  equivalence with `PaperLib.SumuduTransform.sumuduSTMStep`.
- Unnamed `example`s: concrete second-order pantograph delay-differential fixed-point and
  initial-condition sharpness witnesses.

## References

- J.-H. He, *Variational iteration method – a kind of non-linear analytical technique: some
  examples*, Int. J. Non-Linear Mech. 34(4) (1999), 699–708,
  DOI `10.1016/s0020-7462(98)00048-1`.
- M. Tatari and M. Dehghan, *On the convergence of He's variational iteration method*,
  J. Comput. Appl. Math. 207(1) (2007), 121–128, DOI `10.1016/j.cam.2006.07.017`.
- X. Chen and L. Wang, *The variational iteration method for solving a neutral
  functional-differential equation with proportional delays*, Comput. Math. Appl. 59(8) (2010),
  2696–2702, DOI `10.1016/j.camwa.2010.01.037`.
- G.-C. Wu, *Challenge in the variational iteration method – A new approach to identification of
  the Lagrange multipliers*, J. King Saud Univ. Sci. 25(2) (2013), 175–178,
  DOI `10.1016/j.jksus.2012.12.002`.
- G. Gripenberg, S. O. Londen, and O. Staffans, *Volterra Integral and Functional Equations*,
  Cambridge University Press (1990), DOI `10.1017/cbo9780511662805`.
- Y. Zhou, *Basic Theory of Fractional Differential Equations*, World Scientific (2013),
  DOI `10.1142/9069`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.SumuduTransform

/-! ### 1. Sumudu VIM Functional and Lagrange Multipliers -/

section VIMFunctional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $n$-th order Sumudu variational iteration correction functional evaluated at scale `u : ℝ`:
$\mathcal{V}_{n, a}(Y, R_{\mathrm{src}}, \varphi)(u) = Y(u) + \varphi(u) \bullet
\bigl(u^{-n} \bullet Y(u) - \sum_{k=0}^{n-1} u^{-(n-k)} \bullet a_k - R_{\mathrm{src}}(u)\bigr)$. -/
noncomputable def sumuduVIMFunctional
    (n : ℕ) (a : ℕ → E) (Y Rsrc : ℝ → E) (φ : ℝ → ℝ) (u : ℝ) : E :=
  Y u + φ u • ((u ^ n)⁻¹ • Y u - ∑ k ∈ Finset.range n, (u ^ (n - k))⁻¹ • a k - Rsrc u)

/-- Definitional unfolding of `PaperLib.SumuduTransform.sumuduVIMFunctional` as a function of `u`.
-/
theorem sumuduVIMFunctional_def
    (n : ℕ) (a : ℕ → E) (Y Rsrc : ℝ → E) (φ : ℝ → ℝ) :
    sumuduVIMFunctional n a Y Rsrc φ = fun u : ℝ ↦
      Y u + φ u • ((u ^ n)⁻¹ • Y u - ∑ k ∈ Finset.range n, (u ^ (n - k))⁻¹ • a k - Rsrc u) := by
  funext u
  rw [sumuduVIMFunctional]

/-- Pointwise evaluation formula for `PaperLib.SumuduTransform.sumuduVIMFunctional`. -/
@[grind =]
theorem sumuduVIMFunctional_apply
    (n : ℕ) (a : ℕ → E) (Y Rsrc : ℝ → E) (φ : ℝ → ℝ) (u : ℝ) :
    sumuduVIMFunctional n a Y Rsrc φ u =
      Y u + φ u • ((u ^ n)⁻¹ • Y u - ∑ k ∈ Finset.range n, (u ^ (n - k))⁻¹ • a k - Rsrc u) := by
  rw [sumuduVIMFunctional]

/-- **Stationary Lagrange multiplier identification**: on a nontrivial real normed space `E`, for
$u \neq 0$, the restricted variation $\delta Y + \varphi u^{-n} \bullet \delta Y$ vanishes for all
$\delta Y \in E$ if and only if $\varphi = -u^n$. -/
theorem sumuduVIM_lagrange_multiplier_iff [Nontrivial E] (n : ℕ) {u : ℝ} (hu : u ≠ 0)
    (φ : ℝ) :
    (∀ δY : E, δY + φ • ((u ^ n)⁻¹ • δY) = 0) ↔ φ = -(u ^ n) := by
  have hrew : ∀ δY : E, δY + φ • ((u ^ n)⁻¹ • δY) = (1 + φ * (u ^ n)⁻¹) • δY := by
    intro δY
    rw [smul_smul, add_smul, one_smul]
  simp_rw [hrew]
  have hscalar : (∀ δY : E, (1 + φ * (u ^ n)⁻¹) • δY = 0) ↔ 1 + φ * (u ^ n)⁻¹ = 0 := by
    constructor
    · intro h
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact (smul_eq_zero.mp (h v)).resolve_right hv
    · intro h δY
      rw [h, zero_smul]
  rw [hscalar]
  have hun : u ^ n ≠ 0 := pow_ne_zero n hu
  constructor
  · intro h
    have hmul : φ * (u ^ n)⁻¹ = -1 := eq_neg_of_add_eq_zero_right h
    calc
      φ = (φ * (u ^ n)⁻¹) * u ^ n := by rw [mul_assoc, inv_mul_cancel₀ hun, mul_one]
      _ = (-1) * u ^ n := by rw [hmul]
      _ = -(u ^ n) := by ring
  · intro h
    rw [h, neg_mul, mul_inv_cancel₀ hun, add_neg_cancel]

/-- Substituting the stationary multiplier $\varphi(t) = -t^n$ into
`PaperLib.SumuduTransform.sumuduVIMFunctional` at $u \neq 0$ yields
$\sum_{k=0}^{n-1} u^k \bullet a_k + u^n \bullet R_{\mathrm{src}}(u)$. -/
theorem sumuduVIMFunctional_neg_pow (n : ℕ) (a : ℕ → E) (Y Rsrc : ℝ → E)
    {u : ℝ} (hu : u ≠ 0) :
    sumuduVIMFunctional n a Y Rsrc (fun t ↦ -(t ^ n)) u =
      ∑ k ∈ Finset.range n, u ^ k • a k + u ^ n • Rsrc u := by
  rw [sumuduVIMFunctional_apply]
  have hun : u ^ n ≠ 0 := pow_ne_zero n hu
  simp only [smul_sub, neg_smul, smul_smul, Finset.smul_sum, neg_mul, Finset.sum_neg_distrib]
  have hY : u ^ n * (u ^ n)⁻¹ = 1 := mul_inv_cancel₀ hun
  have hsum : (∑ k ∈ Finset.range n, (u ^ n * (u ^ (n - k))⁻¹) • a k) =
      ∑ k ∈ Finset.range n, u ^ k • a k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_range.mp hk).le
    have hunk : u ^ (n - k) ≠ 0 := pow_ne_zero (n - k) hu
    congr 1
    calc
      u ^ n * (u ^ (n - k))⁻¹
        = (u ^ (n - k) * u ^ k) * (u ^ (n - k))⁻¹ := by rw [← pow_add, Nat.sub_add_cancel hkn]
      _ = (u ^ (n - k) * (u ^ (n - k))⁻¹) * u ^ k := by ring
      _ = u ^ k := by rw [mul_inv_cancel₀ hunk, one_mul]
  rw [hY, one_smul, hsum]
  abel

/-- **Variable-coefficient generalized Lagrange multiplier**: on a nontrivial real normed space `E`,
for $u \neq 0$ and $1 + \alpha u^n \neq 0$, the variation
$\delta Y + \varphi (u^{-n} + \alpha) \bullet \delta Y$ vanishes for all $\delta Y \in E$ if and
only if $\varphi = -u^n / (1 + \alpha u^n)$. -/
theorem sumuduVIM_varCoeff_lagrange_multiplier_iff [Nontrivial E] (n : ℕ)
    {α u : ℝ} (hu : u ≠ 0) (hden : 1 + α * u ^ n ≠ 0) (φ : ℝ) :
    (∀ δY : E, δY + φ • (((u ^ n)⁻¹ + α) • δY) = 0) ↔
      φ = -(u ^ n) / (1 + α * u ^ n) := by
  have hrew : ∀ δY : E, δY + φ • (((u ^ n)⁻¹ + α) • δY) =
      (1 + φ * ((u ^ n)⁻¹ + α)) • δY := by
    intro δY
    rw [smul_smul, add_smul, one_smul]
  simp_rw [hrew]
  have hscalar : (∀ δY : E, (1 + φ * ((u ^ n)⁻¹ + α)) • δY = 0) ↔
      1 + φ * ((u ^ n)⁻¹ + α) = 0 := by
    constructor
    · intro h
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact (smul_eq_zero.mp (h v)).resolve_right hv
    · intro h δY
      rw [h, zero_smul]
  rw [hscalar]
  have hun : u ^ n ≠ 0 := pow_ne_zero n hu
  have hden' : 1 + u ^ n * α ≠ 0 := by simpa only [mul_comm] using hden
  have hcoeff : (u ^ n)⁻¹ + α = (1 + α * u ^ n) / u ^ n := by
    field_simp [hun]
  rw [hcoeff]
  constructor
  · intro h
    have hmul : φ * ((1 + α * u ^ n) / u ^ n) = -1 := eq_neg_of_add_eq_zero_right h
    calc
      φ = φ * (((1 + α * u ^ n) / u ^ n) * (u ^ n / (1 + α * u ^ n))) := by
        field_simp [hun, hden']
      _ = (φ * ((1 + α * u ^ n) / u ^ n)) * (u ^ n / (1 + α * u ^ n)) := by ring
      _ = (-1) * (u ^ n / (1 + α * u ^ n)) := by rw [hmul]
      _ = -(u ^ n) / (1 + α * u ^ n) := by ring
  · intro h
    rw [h]
    field_simp [hun, hden']
    ring

end VIMFunctional

/-! ### 2. Explicit STM Operator and Iteration Sequence -/

section STMOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initial Taylor polynomial $\sum_{k=0}^{n-1} \frac{x^k}{k!} \bullet a_k$ matching prescribed
initial derivatives $y^{[k]}(0) = a_k$ for $0 \le k < n$. -/
noncomputable def sumuduInitPoly (n : ℕ) (a : ℕ → E) (x : ℝ) : E :=
  ∑ k ∈ Finset.range n, (x ^ k / (k.factorial : ℝ)) • a k

/-- Definitional unfolding of `PaperLib.SumuduTransform.sumuduInitPoly` as a function of `x`. -/
theorem sumuduInitPoly_def (n : ℕ) (a : ℕ → E) :
    sumuduInitPoly n a = fun x : ℝ ↦ ∑ k ∈ Finset.range n, (x ^ k / (k.factorial : ℝ)) • a k := by
  funext x
  rw [sumuduInitPoly]

/-- Pointwise evaluation formula for `PaperLib.SumuduTransform.sumuduInitPoly`. -/
@[grind =]
theorem sumuduInitPoly_apply (n : ℕ) (a : ℕ → E) (x : ℝ) :
    sumuduInitPoly n a x = ∑ k ∈ Finset.range n, (x ^ k / (k.factorial : ℝ)) • a k := by
  rw [sumuduInitPoly]

/-- Explicit Sumudu variational iteration (STM) step operator:
$\mathcal{T}_{n, a, F}(y)(x) = \sum_{k=0}^{n-1} \frac{x^k}{k!} \bullet a_k +
(\mathcal{J}^n (t \mapsto F(t, y)))(x)$. -/
noncomputable def sumuduSTMStep
    (n : ℕ) (a : ℕ → E) (F : ℝ → (ℝ → E) → E) (y : ℝ → E) (x : ℝ) : E :=
  sumuduInitPoly n a x + cauchyIntegral n (fun t ↦ F t y) x

/-- Definitional unfolding of `PaperLib.SumuduTransform.sumuduSTMStep` as a function of `x`. -/
theorem sumuduSTMStep_def
    (n : ℕ) (a : ℕ → E) (F : ℝ → (ℝ → E) → E) (y : ℝ → E) :
    sumuduSTMStep n a F y =
      fun x : ℝ ↦ sumuduInitPoly n a x + cauchyIntegral n (fun t ↦ F t y) x := by
  funext x
  rw [sumuduSTMStep]

/-- Pointwise evaluation formula for `PaperLib.SumuduTransform.sumuduSTMStep`. -/
@[grind =]
theorem sumuduSTMStep_apply
    (n : ℕ) (a : ℕ → E) (F : ℝ → (ℝ → E) → E) (y : ℝ → E) (x : ℝ) :
    sumuduSTMStep n a F y x =
      sumuduInitPoly n a x + cauchyIntegral n (fun t ↦ F t y) x := by
  rw [sumuduSTMStep]

/-- Picard-type STM iteration sequence $y_{m+1} = \mathcal{T}_{n, a, F}(y_m)$ starting from `y₀`.
-/
noncomputable def sumuduSTMIter
    (n : ℕ) (a : ℕ → E) (F : ℝ → (ℝ → E) → E) (y₀ : ℝ → E) : ℕ → (ℝ → E)
  | 0 => y₀
  | m + 1 => sumuduSTMStep n a F (sumuduSTMIter n a F y₀ m)

/-- Zero-th iterate of `PaperLib.SumuduTransform.sumuduSTMIter` is the initial guess `y₀`. -/
@[simp, grind =]
theorem sumuduSTMIter_zero
    (n : ℕ) (a : ℕ → E) (F : ℝ → (ℝ → E) → E) (y₀ : ℝ → E) :
    sumuduSTMIter n a F y₀ 0 = y₀ := by
  simp [sumuduSTMIter]

/-- Successor step of `PaperLib.SumuduTransform.sumuduSTMIter` applies
`PaperLib.SumuduTransform.sumuduSTMStep` to the previous iterate. -/
@[simp, grind =]
theorem sumuduSTMIter_succ
    (n : ℕ) (a : ℕ → E) (F : ℝ → (ℝ → E) → E) (y₀ : ℝ → E) (m : ℕ) :
    sumuduSTMIter n a F y₀ (m + 1) =
      sumuduSTMStep n a F (sumuduSTMIter n a F y₀ m) := by
  simp [sumuduSTMIter]

/-- Definitional unfolding of `PaperLib.SumuduTransform.sumuduSTMIter` via `Nat.rec`. -/
theorem sumuduSTMIter_def
    (n : ℕ) (a : ℕ → E) (F : ℝ → (ℝ → E) → E) (y₀ : ℝ → E) :
    sumuduSTMIter n a F y₀ = Nat.rec y₀ (fun _ ih ↦ sumuduSTMStep n a F ih) := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih => rw [sumuduSTMIter_succ, ih]

/-- Pointwise evaluation of `PaperLib.SumuduTransform.sumuduSTMIter` at index `0`. -/
theorem sumuduSTMIter_apply_zero
    (n : ℕ) (a : ℕ → E) (F : ℝ → (ℝ → E) → E) (y₀ : ℝ → E) (x : ℝ) :
    sumuduSTMIter n a F y₀ 0 x = y₀ x := by
  simp [sumuduSTMIter]

/-- Pointwise evaluation of `PaperLib.SumuduTransform.sumuduSTMIter` at successor index `m + 1`.
-/
theorem sumuduSTMIter_apply_succ
    (n : ℕ) (a : ℕ → E) (F : ℝ → (ℝ → E) → E) (y₀ : ℝ → E) (m : ℕ) (x : ℝ) :
    sumuduSTMIter n a F y₀ (m + 1) x =
      sumuduSTMStep n a F (sumuduSTMIter n a F y₀ m) x := by
  simp [sumuduSTMIter]

end STMOperator

/-! ### 3. Sumudu Transform of Initial Polynomials and STM Steps -/

section SumuduTransformEval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sumuduIntegrableAt_smul_const {f : ℝ → ℝ} {u : ℝ}
    (hf : SumuduIntegrableAt f u) (v : E) :
    SumuduIntegrableAt (fun x ↦ f x • v) u := by
  rw [sumuduIntegrableAt_iff] at hf ⊢
  refine (MeasureTheory.integrableOn_congr_fun (fun x _ ↦ ?_)
    measurableSet_Ioi).2 (hf.smul_const v)
  rw [smul_smul, smul_eq_mul]

private lemma sumuduTransform_smul_const [CompleteSpace E] (f : ℝ → ℝ) (u : ℝ) (v : E) :
    sumuduTransform (fun x ↦ f x • v) u =
      sumuduTransform f u • v := by
  rw [sumuduTransform_apply, sumuduTransform_apply]
  have h : (fun x : ℝ ↦ Real.exp (-x) • (f (u * x) • v)) =
      fun x : ℝ ↦ (Real.exp (-x) • f (u * x)) • v := by
    ext x
    rw [smul_smul, smul_eq_mul]
  rw [h, integral_smul_const]

private lemma sumuduIntegrableAt_initTerm (k : ℕ) (v : E) (u : ℝ) :
    SumuduIntegrableAt (fun x : ℝ ↦ (x ^ k / (k.factorial : ℝ)) • v) u := by
  simpa only [div_eq_inv_mul] using
    sumuduIntegrableAt_smul_const
      ((sumuduIntegrableAt_pow k u).const_mul (k.factorial : ℝ)⁻¹) v

private lemma sumuduTransform_initTerm [CompleteSpace E] (k : ℕ) (v : E) (u : ℝ) :
    sumuduTransform (fun x : ℝ ↦ (x ^ k / (k.factorial : ℝ)) • v) u =
      u ^ k • v := by
  have hdiv : (fun x : ℝ ↦ (x ^ k / (k.factorial : ℝ)) • v) =
      fun x : ℝ ↦ ((k.factorial : ℝ)⁻¹ * x ^ k) • v := by
    ext x
    rw [div_eq_inv_mul]
  rw [hdiv, sumuduTransform_smul_const, sumuduTransform_const_mul, sumuduTransform_pow]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Every initial Taylor polynomial `PaperLib.SumuduTransform.sumuduInitPoly n a` is Sumudu
integrable at every scale parameter `u : ℝ`. -/
theorem sumuduIntegrableAt_sumuduInitPoly (n : ℕ) (a : ℕ → E) (u : ℝ) :
    SumuduIntegrableAt (sumuduInitPoly n a) u := by
  induction n with
  | zero =>
    have hzero : sumuduInitPoly 0 a = (0 : ℝ → E) := by
      ext x
      simp [sumuduInitPoly_apply]
    rw [hzero]
    exact sumuduIntegrableAt_zero u
  | succ n ih =>
    have hsucc : sumuduInitPoly (n + 1) a =
        fun x : ℝ ↦ sumuduInitPoly n a x + (x ^ n / (n.factorial : ℝ)) • a n := by
      ext x
      simp [sumuduInitPoly_apply, Finset.sum_range_succ]
    rw [hsucc]
    exact ih.add (sumuduIntegrableAt_initTerm n (a n) u)

/-- On a real Banach space `E`, the Sumudu transform of
`PaperLib.SumuduTransform.sumuduInitPoly n a` at `u : ℝ` is
$\sum_{k=0}^{n-1} u^k \bullet a_k$. -/
theorem sumuduTransform_sumuduInitPoly [CompleteSpace E] (n : ℕ) (a : ℕ → E) (u : ℝ) :
    sumuduTransform (sumuduInitPoly n a) u =
      ∑ k ∈ Finset.range n, u ^ k • a k := by
  induction n with
  | zero =>
    have hzero : sumuduInitPoly 0 a = fun _ : ℝ ↦ (0 : E) := by
      ext x
      simp [sumuduInitPoly_apply]
    rw [hzero, sumuduTransform_zero', Finset.sum_range_zero]
  | succ n ih =>
    have hsucc : sumuduInitPoly (n + 1) a =
        fun x : ℝ ↦ sumuduInitPoly n a x + (x ^ n / (n.factorial : ℝ)) • a n := by
      ext x
      simp [sumuduInitPoly_apply, Finset.sum_range_succ]
    rw [hsucc, sumuduTransform_add (sumuduIntegrableAt_sumuduInitPoly n a u)
      (sumuduIntegrableAt_initTerm n (a n) u), ih, sumuduTransform_initTerm,
      Finset.sum_range_succ]

/-- Sumudu integrability of `PaperLib.SumuduTransform.sumuduSTMStep n a F y` when
$t \mapsto F(t, y)$ is continuous and satisfies $\|F(t, y)\| \le M \mathrm{e}^{c t}$ on
$[0, \infty)$ ($M \ge 0$, $c \ge 0$) with $u > 0$ and $(c + 1) u < 1$. -/
theorem sumuduIntegrableAt_sumuduSTMStep [CompleteSpace E] (n : ℕ) (a : ℕ → E)
    (F : ℝ → (ℝ → E) → E) (y : ℝ → E) (hF : Continuous (fun t ↦ F t y))
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hbound : ∀ t ≥ 0, ‖F t y‖ ≤ M * Real.exp (c * t))
    {u : ℝ} (hu : 0 < u) (hcu : (c + 1) * u < 1) :
    SumuduIntegrableAt (sumuduSTMStep n a F y) u := by
  rw [sumuduSTMStep_def]
  exact (sumuduIntegrableAt_sumuduInitPoly n a u).add
    (sumuduIntegrableAt_cauchyIntegral hF hM hc hbound n hu hcu)

/-- **Sumudu transform of an STM step**: if $t \mapsto F(t, y)$ is continuous and satisfies
$\|F(t, y)\| \le M \mathrm{e}^{c t}$ on $[0, \infty)$ ($M \ge 0$, $c \ge 0$), then for every
$u > 0$ with $(c + 1) u < 1$,
$\mathcal{S}[\mathcal{T}_{n, a, F}(y)](u) = \sum_{k=0}^{n-1} u^k \bullet a_k +
u^n \bullet \mathcal{S}[t \mapsto F(t, y)](u)$. -/
theorem sumuduTransform_sumuduSTMStep [CompleteSpace E] (n : ℕ) (a : ℕ → E)
    (F : ℝ → (ℝ → E) → E) (y : ℝ → E) (hF : Continuous (fun t ↦ F t y))
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hbound : ∀ t ≥ 0, ‖F t y‖ ≤ M * Real.exp (c * t))
    {u : ℝ} (hu : 0 < u) (hcu : (c + 1) * u < 1) :
    sumuduTransform (sumuduSTMStep n a F y) u =
      ∑ k ∈ Finset.range n, u ^ k • a k +
        u ^ n • sumuduTransform (fun t ↦ F t y) u := by
  rw [sumuduSTMStep_def,
    sumuduTransform_add (sumuduIntegrableAt_sumuduInitPoly n a u)
      (sumuduIntegrableAt_cauchyIntegral hF hM hc hbound n hu hcu),
    sumuduTransform_sumuduInitPoly,
    sumuduTransform_cauchyIntegral hF hM hc hbound n hu hcu]

end SumuduTransformEval

/-! ### 4. Smoothness, Iterated Derivatives, and Fixed-Point Equivalence -/

section FixedPointEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The initial Taylor polynomial `PaperLib.SumuduTransform.sumuduInitPoly n a` is $C^m$ smooth on
$\mathbb{R}$ for every order $m \in \mathbb{N}$. -/
theorem contDiff_sumuduInitPoly (m n : ℕ) (a : ℕ → E) :
    ContDiff ℝ m (sumuduInitPoly n a) := by
  rw [sumuduInitPoly_def]
  exact ContDiff.sum fun k _ ↦
    ((contDiff_id.pow k).div_const (k.factorial : ℝ)).smul contDiff_const

/-- For $n \le j$, the $j$-th iterated derivative of `PaperLib.SumuduTransform.sumuduInitPoly n a`
vanishes identically on $\mathbb{R}$. -/
theorem iteratedDeriv_sumuduInitPoly_of_le {j n : ℕ} (hjn : n ≤ j) (a : ℕ → E) (x : ℝ) :
    iteratedDeriv j (sumuduInitPoly n a) x = 0 := by
  rw [sumuduInitPoly_def, iteratedDeriv_fun_sum]
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k < j := (Finset.mem_range.mp hk).trans_le hjn
    have hcd : ContDiffAt ℝ j (fun t : ℝ ↦ t ^ k / (k.factorial : ℝ)) x :=
      ((contDiff_id.pow k).div_const (k.factorial : ℝ)).contDiffAt
    rw [iteratedDeriv_smul_const hcd, iteratedDeriv_div_const, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr hkj]
    simp
  · intro k _
    exact (((contDiff_id.pow k).div_const (k.factorial : ℝ)).smul contDiff_const).contDiffAt

/-- For $j < n$, the $j$-th iterated derivative of `PaperLib.SumuduTransform.sumuduInitPoly n a`
at $0$ equals `a j`. -/
theorem iteratedDeriv_sumuduInitPoly_zero {j n : ℕ} (hjn : j < n) (a : ℕ → E) :
    iteratedDeriv j (sumuduInitPoly n a) 0 = a j := by
  rw [sumuduInitPoly_def, iteratedDeriv_fun_sum]
  · have hterm : ∀ k ∈ Finset.range n,
        iteratedDeriv j (fun t : ℝ ↦ (t ^ k / (k.factorial : ℝ)) • a k) 0 =
          if k = j then a j else 0 := by
      intro k _
      have hcd : ContDiffAt ℝ j (fun t : ℝ ↦ t ^ k / (k.factorial : ℝ)) 0 :=
        ((contDiff_id.pow k).div_const (k.factorial : ℝ)).contDiffAt
      rw [iteratedDeriv_smul_const hcd, iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
      by_cases hjk : j = k
      · subst hjk
        have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        simp [hfac]
      · simp [hjk, Ne.symm hjk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hjn]
  · intro k _
    exact (((contDiff_id.pow k).div_const (k.factorial : ℝ)).smul contDiff_const).contDiffAt

/-- When $t \mapsto F(t, y)$ is continuous on $\mathbb{R}$ and `E` is complete,
`PaperLib.SumuduTransform.sumuduSTMStep n a F y` is $C^n$ smooth on $\mathbb{R}$. -/
theorem contDiff_sumuduSTMStep [CompleteSpace E] (n : ℕ) (a : ℕ → E)
    (F : ℝ → (ℝ → E) → E) {y : ℝ → E} (hF : Continuous (fun t ↦ F t y)) :
    ContDiff ℝ n (sumuduSTMStep n a F y) := by
  rw [sumuduSTMStep_def]
  exact (contDiff_sumuduInitPoly n n a).add (contDiff_cauchyIntegral hF n)

/-- When $t \mapsto F(t, y)$ is continuous on $\mathbb{R}$ and `E` is complete, the $n$-th
iterated derivative of `PaperLib.SumuduTransform.sumuduSTMStep n a F y` at every $x \in \mathbb{R}$
equals `F x y`. -/
theorem iteratedDeriv_sumuduSTMStep_self [CompleteSpace E] (n : ℕ) (a : ℕ → E)
    (F : ℝ → (ℝ → E) → E) {y : ℝ → E} (hF : Continuous (fun t ↦ F t y)) (x : ℝ) :
    iteratedDeriv n (sumuduSTMStep n a F y) x = F x y := by
  rw [sumuduSTMStep_def, iteratedDeriv_fun_add
    (contDiff_sumuduInitPoly n n a).contDiffAt
    (contDiff_cauchyIntegral hF n).contDiffAt,
    iteratedDeriv_sumuduInitPoly_of_le le_rfl a x,
    iteratedDeriv_cauchyIntegral_self hF n, zero_add]

/-- When $t \mapsto F(t, y)$ is continuous on $\mathbb{R}$ and `E` is complete, for every $k < n$
the $k$-th iterated derivative of `PaperLib.SumuduTransform.sumuduSTMStep n a F y` at $0$ equals
`a k`. -/
theorem iteratedDeriv_sumuduSTMStep_zero [CompleteSpace E] {k n : ℕ} (hkn : k < n)
    (a : ℕ → E) (F : ℝ → (ℝ → E) → E) {y : ℝ → E} (hF : Continuous (fun t ↦ F t y)) :
    iteratedDeriv k (sumuduSTMStep n a F y) 0 = a k := by
  have hk_le : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hkn.le
  rw [sumuduSTMStep_def, iteratedDeriv_fun_add
    ((contDiff_sumuduInitPoly n n a).of_le hk_le).contDiffAt
    ((contDiff_cauchyIntegral hF n).of_le hk_le).contDiffAt,
    iteratedDeriv_sumuduInitPoly_zero hkn a,
    iteratedDeriv_cauchyIntegral_zero hF hkn, add_zero]

private lemma eqOn_Ici_zero_of_deriv_eq_zero {f : ℝ → E}
    (hf : Differentiable ℝ f) (hf0 : f 0 = 0) (hf' : ∀ x ≥ 0, deriv f x = 0) :
    ∀ x ≥ 0, f x = 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact hf0
  · have hconst : ∀ y ∈ Set.Ioi (0 : ℝ), ∀ z ∈ Set.Ioi (0 : ℝ), f y = f z :=
      fun y hy z hz ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hf.differentiableOn
        (fun t (ht : 0 < t) ↦ hf' t ht.le) hy hz
    have hev : f =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ f x :=
      eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hconst y hy x hx_pos
    have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      hf.continuous.continuousWithinAt
    exact (tendsto_nhds_unique_of_eventuallyEq htend tendsto_const_nhds hev).symm.trans hf0

private lemma eqOn_Ici_zero_of_iteratedDeriv_eq_zero {n : ℕ} {w : ℝ → E}
    (hw_cd : ContDiff ℝ n w) (hw_init : ∀ k < n, iteratedDeriv k w 0 = 0)
    (hw_deriv : ∀ x ≥ 0, iteratedDeriv n w x = 0) :
    ∀ x ≥ 0, w x = 0 := by
  have hback : ∀ d ≤ n, ∀ x ≥ 0, iteratedDeriv (n - d) w x = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ x hx
      simpa using hw_deriv x hx
    | succ d ih =>
      intro hdn x hx
      have hdn' : d ≤ n := Nat.le_of_succ_le hdn
      have ihd : ∀ t ≥ 0, iteratedDeriv (n - d) w t = 0 := ih hdn'
      set k : ℕ := n - (d + 1)
      have hkn : k < n := by omega
      have hk_succ : k + 1 = n - d := by omega
      have hcd : ContDiff ℝ (k + 1) w := hw_cd.of_le (by exact_mod_cast (show k + 1 ≤ n by omega))
      have hdiff : Differentiable ℝ (iteratedDeriv k w) := hcd.differentiable_iteratedDeriv' k
      have hderiv : ∀ t ≥ 0, deriv (iteratedDeriv k w) t = 0 := by
        intro t ht
        rw [← iteratedDeriv_succ, hk_succ]
        exact ihd t ht
      exact eqOn_Ici_zero_of_deriv_eq_zero hdiff (hw_init k hkn) hderiv x hx
  simpa using hback n le_rfl

private lemma eq_zero_of_iteratedDeriv_eq_zero {n : ℕ} {w : ℝ → E}
    (hw_cd : ContDiff ℝ n w) (hw_init : ∀ k < n, iteratedDeriv k w 0 = 0)
    (hw_deriv : ∀ x : ℝ, iteratedDeriv n w x = 0) :
    ∀ x : ℝ, w x = 0 := by
  have hback : ∀ d ≤ n, ∀ x : ℝ, iteratedDeriv (n - d) w x = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ x
      simpa using hw_deriv x
    | succ d ih =>
      intro hdn x
      have hdn' : d ≤ n := Nat.le_of_succ_le hdn
      have ihd : ∀ t : ℝ, iteratedDeriv (n - d) w t = 0 := ih hdn'
      set k : ℕ := n - (d + 1)
      have hkn : k < n := by omega
      have hk_succ : k + 1 = n - d := by omega
      have hcd : ContDiff ℝ (k + 1) w := hw_cd.of_le (by exact_mod_cast (show k + 1 ≤ n by omega))
      have hdiff : Differentiable ℝ (iteratedDeriv k w) := hcd.differentiable_iteratedDeriv' k
      have hderiv : ∀ t : ℝ, deriv (iteratedDeriv k w) t = 0 := by
        intro t
        rw [← iteratedDeriv_succ, hk_succ]
        exact ihd t
      rw [is_const_of_deriv_eq_zero hdiff hderiv x 0, hw_init k hkn]
  simpa using hback n le_rfl

/-- Higher-order initial-value problem solution predicate on $[0, \infty)$:
$y \in C^n(\mathbb{R}; E)$ satisfies $y^{[n]}(x) = F(x, y)$ for all $x \ge 0$ and
$y^{[k]}(0) = a_k$ for all $0 \le k < n$. -/
def IsHigherOrderIVPSolOn
    (n : ℕ) (a : ℕ → E) (F : ℝ → (ℝ → E) → E) (y : ℝ → E) : Prop :=
  ContDiff ℝ n y ∧ (∀ x ≥ 0, iteratedDeriv n y x = F x y) ∧ (∀ k < n, iteratedDeriv k y 0 = a k)

/-- Definitional unfolding of `PaperLib.SumuduTransform.IsHigherOrderIVPSolOn`. -/
theorem isHigherOrderIVPSolOn_def
    (n : ℕ) (a : ℕ → E) (F : ℝ → (ℝ → E) → E) (y : ℝ → E) :
    IsHigherOrderIVPSolOn n a F y =
      (ContDiff ℝ n y ∧ (∀ x ≥ 0, iteratedDeriv n y x = F x y) ∧
        (∀ k < n, iteratedDeriv k y 0 = a k)) := by
  rw [IsHigherOrderIVPSolOn]

/-- Equivalence characterization of `PaperLib.SumuduTransform.IsHigherOrderIVPSolOn`. -/
@[grind =]
theorem isHigherOrderIVPSolOn_iff
    (n : ℕ) (a : ℕ → E) (F : ℝ → (ℝ → E) → E) (y : ℝ → E) :
    IsHigherOrderIVPSolOn n a F y ↔
      ContDiff ℝ n y ∧ (∀ x ≥ 0, iteratedDeriv n y x = F x y) ∧
        (∀ k < n, iteratedDeriv k y 0 = a k) :=
  Iff.rfl

/-- Any solution of `PaperLib.SumuduTransform.IsHigherOrderIVPSolOn n a F y` is $C^n$ smooth on
$\mathbb{R}$. -/
theorem IsHigherOrderIVPSolOn.contDiff {n : ℕ} {a : ℕ → E} {F : ℝ → (ℝ → E) → E} {y : ℝ → E}
    (h : IsHigherOrderIVPSolOn n a F y) : ContDiff ℝ n y :=
  h.1

/-- Any solution of `PaperLib.SumuduTransform.IsHigherOrderIVPSolOn n a F y` satisfies
$y^{[n]}(x) = F(x, y)$ for all $x \ge 0$. -/
theorem IsHigherOrderIVPSolOn.iteratedDeriv_eq {n : ℕ} {a : ℕ → E} {F : ℝ → (ℝ → E) → E}
    {y : ℝ → E} (h : IsHigherOrderIVPSolOn n a F y) {x : ℝ} (hx : 0 ≤ x) :
    iteratedDeriv n y x = F x y :=
  h.2.1 x hx

/-- Any solution of `PaperLib.SumuduTransform.IsHigherOrderIVPSolOn n a F y` satisfies
$y^{[k]}(0) = a_k$ for all $k < n$. -/
theorem IsHigherOrderIVPSolOn.iteratedDeriv_zero {n : ℕ} {a : ℕ → E} {F : ℝ → (ℝ → E) → E}
    {y : ℝ → E} (h : IsHigherOrderIVPSolOn n a F y) {k : ℕ} (hk : k < n) :
    iteratedDeriv k y 0 = a k :=
  h.2.2 k hk

/-- **Fixed-point equivalence for higher-order IVPs on $[0, \infty)$**: on a real Banach space `E`,
for $n \ge 1$, $y \in C^n(\mathbb{R}; E)$, and continuous $t \mapsto F(t, y)$,
$\mathcal{T}_{n, a, F}(y)(x) = y(x)$ for all $x \ge 0$ if and only if
`PaperLib.SumuduTransform.IsHigherOrderIVPSolOn n a F y`. -/
theorem sumuduSTMStep_eq_iff_isHigherOrderIVPSolOn [CompleteSpace E]
    {n : ℕ} (hn : 1 ≤ n) (a : ℕ → E) (F : ℝ → (ℝ → E) → E)
    {y : ℝ → E} (hy : ContDiff ℝ n y) (hF : Continuous (fun t ↦ F t y)) :
    (∀ x ≥ 0, sumuduSTMStep n a F y x = y x) ↔ IsHigherOrderIVPSolOn n a F y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hT_cd : ContDiff ℝ (m + 1) (sumuduSTMStep (m + 1) a F y) :=
    contDiff_sumuduSTMStep (m + 1) a F hF
  constructor
  · intro heq
    have hEqOn_Ioi : Set.EqOn (sumuduSTMStep (m + 1) a F y) y (Set.Ioi 0) :=
      fun x hx ↦ heq x hx.le
    have hIoi_deriv : ∀ j : ℕ, ∀ x > 0,
        iteratedDeriv j (sumuduSTMStep (m + 1) a F y) x = iteratedDeriv j y x :=
      fun j x hx ↦ hEqOn_Ioi.iteratedDeriv_of_isOpen isOpen_Ioi j hx
    have hderiv_Ioi : ∀ x > 0, iteratedDeriv (m + 1) y x = F x y := by
      intro x hx
      rw [← hIoi_deriv (m + 1) x hx, iteratedDeriv_sumuduSTMStep_self (m + 1) a F hF x]
    refine ⟨hy, fun x hx ↦ ?_, fun k hk ↦ ?_⟩
    · rcases eq_or_lt_of_le hx with rfl | hx_pos
      · have hev : iteratedDeriv (m + 1) y =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦ F t y :=
          eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hderiv_Ioi t ht
        exact tendsto_nhds_unique_of_eventuallyEq
          (hy.continuous_iteratedDeriv' (m + 1)).continuousWithinAt hF.continuousWithinAt hev
      · exact hderiv_Ioi x hx_pos
    · have hk_le : (k : WithTop ℕ∞) ≤ m + 1 := by exact_mod_cast hk.le
      have hyk_cont : Continuous (iteratedDeriv k y) :=
        (hy.of_le hk_le).continuous_iteratedDeriv' k
      have hTk_cont : Continuous (iteratedDeriv k (sumuduSTMStep (m + 1) a F y)) :=
        (hT_cd.of_le hk_le).continuous_iteratedDeriv' k
      have hev : iteratedDeriv k y =ᶠ[𝓝[>] (0 : ℝ)]
          iteratedDeriv k (sumuduSTMStep (m + 1) a F y) :=
        eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hIoi_deriv k t ht).symm
      rw [tendsto_nhds_unique_of_eventuallyEq hyk_cont.continuousWithinAt
        hTk_cont.continuousWithinAt hev, iteratedDeriv_sumuduSTMStep_zero hk a F hF]
  · intro hsol x hx
    let w : ℝ → E := fun t ↦ sumuduSTMStep (m + 1) a F y t - y t
    have hw_cd : ContDiff ℝ (m + 1) w := hT_cd.sub hy
    have hw_deriv : ∀ t ≥ 0, iteratedDeriv (m + 1) w t = 0 := by
      intro t ht
      rw [iteratedDeriv_fun_sub hT_cd.contDiffAt hy.contDiffAt,
        iteratedDeriv_sumuduSTMStep_self (m + 1) a F hF t, hsol.iteratedDeriv_eq ht, sub_self]
    have hw_init : ∀ k < m + 1, iteratedDeriv k w 0 = 0 := by
      intro k hk
      have hk_le : (k : WithTop ℕ∞) ≤ m + 1 := by exact_mod_cast hk.le
      rw [iteratedDeriv_fun_sub (hT_cd.of_le hk_le).contDiffAt (hy.of_le hk_le).contDiffAt,
        iteratedDeriv_sumuduSTMStep_zero hk a F hF, hsol.iteratedDeriv_zero hk, sub_self]
    exact sub_eq_zero.mp (eqOn_Ici_zero_of_iteratedDeriv_eq_zero hw_cd hw_init hw_deriv x hx)

/-- **Global fixed-point equivalence for higher-order IVPs on $\mathbb{R}$**: on a real Banach
space `E`, for $y \in C^n(\mathbb{R}; E)$ and continuous $t \mapsto F(t, y)$,
$\mathcal{T}_{n, a, F}(y)(x) = y(x)$ for all $x \in \mathbb{R}$ if and only if
$y^{[n]}(x) = F(x, y)$ for all $x \in \mathbb{R}$ and $y^{[k]}(0) = a_k$ for all $0 \le k < n$. -/
theorem sumuduSTMStep_eq_iff_isHigherOrderIVPSol [CompleteSpace E]
    {n : ℕ} (a : ℕ → E) (F : ℝ → (ℝ → E) → E)
    {y : ℝ → E} (hy : ContDiff ℝ n y) (hF : Continuous (fun t ↦ F t y)) :
    (∀ x : ℝ, sumuduSTMStep n a F y x = y x) ↔
      (∀ x : ℝ, iteratedDeriv n y x = F x y) ∧ (∀ k < n, iteratedDeriv k y 0 = a k) := by
  have hT_cd : ContDiff ℝ n (sumuduSTMStep n a F y) := contDiff_sumuduSTMStep n a F hF
  constructor
  · intro heq
    have hfun : sumuduSTMStep n a F y = y := funext heq
    refine ⟨fun x ↦ ?_, fun k hk ↦ ?_⟩
    · nth_rw 1 [← hfun]
      exact iteratedDeriv_sumuduSTMStep_self n a F hF x
    · nth_rw 1 [← hfun]
      exact iteratedDeriv_sumuduSTMStep_zero hk a F hF
  · rintro ⟨hderiv, hinit⟩ x
    let w : ℝ → E := fun t ↦ sumuduSTMStep n a F y t - y t
    have hw_cd : ContDiff ℝ n w := hT_cd.sub hy
    have hw_deriv : ∀ t : ℝ, iteratedDeriv n w t = 0 := by
      intro t
      rw [iteratedDeriv_fun_sub hT_cd.contDiffAt hy.contDiffAt,
        iteratedDeriv_sumuduSTMStep_self n a F hF t, hderiv t, sub_self]
    have hw_init : ∀ k < n, iteratedDeriv k w 0 = 0 := by
      intro k hk
      have hk_le : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hk.le
      rw [iteratedDeriv_fun_sub (hT_cd.of_le hk_le).contDiffAt (hy.of_le hk_le).contDiffAt,
        iteratedDeriv_sumuduSTMStep_zero hk a F hF, hinit k hk, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_iteratedDeriv_eq_zero hw_cd hw_init hw_deriv x)

end FixedPointEquivalence

/-! ### 5. Pantograph Delay-Differential and Initial-Condition Sharpness Witnesses -/

section Witnesses

-- Concrete pantograph delay-differential witness for `PaperLib.SumuduTransform.sumuduSTMStep`:
-- for $F(t, y) = 8 y(t / 2) - t y'(t) + 2$ and homogeneous initial data $a_k = 0$, the quadratic
-- function $y(x) = x^2$ is a global fixed point of `PaperLib.SumuduTransform.sumuduSTMStep 2 a F`.
example :
    let F : ℝ → (ℝ → ℝ) → ℝ := fun t y ↦ 8 * y (t / 2) - t * deriv y t + 2
    let a : ℕ → ℝ := fun _ ↦ 0
    let y : ℝ → ℝ := fun x ↦ x ^ 2
    ∀ x : ℝ, sumuduSTMStep 2 a F y x = y x := by
  intro F a y
  have hy : ContDiff ℝ 2 y := by fun_prop
  have hderiv_y : ∀ t : ℝ, deriv y t = 2 * t := by
    intro t
    have hd : HasDerivAt y (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    exact hd.deriv
  have hF_eq : (fun t : ℝ ↦ F t y) = fun _ : ℝ ↦ (2 : ℝ) := by
    ext t
    simp only [F, y, hderiv_y t]
    ring
  have hF : Continuous (fun t : ℝ ↦ F t y) := by
    rw [hF_eq]
    exact continuous_const
  rw [sumuduSTMStep_eq_iff_isHigherOrderIVPSol a F hy hF]
  refine ⟨fun x ↦ ?_, fun k hk ↦ ?_⟩
  · have h2 : iteratedDeriv 2 y x = 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hfun : deriv y = fun t : ℝ ↦ 2 * t := funext hderiv_y
      rw [hfun]
      have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact hd2.deriv
    rw [h2, congrFun hF_eq x]
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk0 | rfl
    · obtain rfl := Nat.lt_one_iff.mp hk0
      simp [y, a]
    · simp [iteratedDeriv_one, hderiv_y 0, a]

-- Initial-condition sharpness witness for `PaperLib.SumuduTransform.sumuduSTMStep`: shifting
-- $a_0$ from $0$ to $1$ in the second-order pantograph problem breaks the fixed-point equation at
-- $x = 0$, yielding `PaperLib.SumuduTransform.sumuduSTMStep 2 a F y 0 = 1 ≠ 0 = y 0`.
example :
    let F : ℝ → (ℝ → ℝ) → ℝ := fun t y ↦ 8 * y (t / 2) - t * deriv y t + 2
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let y : ℝ → ℝ := fun x ↦ x ^ 2
    sumuduSTMStep 2 a F y 0 = 1 ∧ sumuduSTMStep 2 a F y 0 ≠ y 0 := by
  intro F a y
  have h0 : sumuduSTMStep 2 a F y 0 = 1 := by
    rw [sumuduSTMStep_apply, sumuduInitPoly_apply,
      show (2 : ℕ) = 1 + 1 from rfl, cauchyIntegral_succ_zero, add_zero,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [a]
  refine ⟨h0, ?_⟩
  rw [h0]
  simp [y]

end Witnesses

end PaperLib.SumuduTransform
