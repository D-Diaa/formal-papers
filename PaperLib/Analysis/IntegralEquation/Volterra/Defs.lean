module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Volterra Integral Operators, Iterated Kernels, and Second-Kind Solutions

This module defines the core operator and kernel objects for linear Volterra integral equations of
the second kind on Banach spaces:
* `MeasureTheory.volterraOp`: the Bochner interval-integral Volterra operator
  $(\mathcal{V}_{K, a} u)(t) = \int_a^t K(t, s)(u(s))\,ds$ anchored at $a \in \mathbb{R}$, together
  with its basic algebraic identities (`volterraOp_same`, `volterraOp_zero_left`,
  `volterraOp_zero_right`, `volterraOp_smul_left`, `volterraOp_neg_right`, `volterraOp_smul_right`).
* `MeasureTheory.iteratedVolterraOp` and `MeasureTheory.volterraNeumannSolution`: the $n$-fold
  iterated Volterra operators $\mathcal{V}_{K, a}^n$ and the Volterra Neumann series
  $u_\star(t) = \sum_{n = 0}^\infty (\mathcal{V}_{K, a}^n f)(t)$.
* `MeasureTheory.IsVolterraSecondKindSolutionOn`: continuous solutions of
  $u - \mathcal{V}_{K, a} u = f$ on $[a, b]$, initial-value agreement, and right-endpoint
  restriction.
* `MeasureTheory.iteratedVolterraKernel` and `MeasureTheory.volterraResolventKernel`: recursively
  defined iterated Volterra kernels
  $K_{n + 1}(t, s) = \int_s^t K(t, \tau) \circ K_n(\tau, s)\,d\tau$ and the Volterra resolvent
  kernel series $R_K(t, s) = \sum_{n = 0}^\infty K_n(t, s)$.

## Main declarations

* `MeasureTheory.volterraOp`, `MeasureTheory.volterraOp_def`, `MeasureTheory.volterraOp_apply`,
  `MeasureTheory.volterraOp_same`, `MeasureTheory.volterraOp_zero_left`,
  `MeasureTheory.volterraOp_zero_right`, `MeasureTheory.volterraOp_smul_left`,
  `MeasureTheory.volterraOp_neg_right`, `MeasureTheory.volterraOp_smul_right`.
* `MeasureTheory.iteratedVolterraOp`, `MeasureTheory.iteratedVolterraOp_def`,
  `MeasureTheory.iteratedVolterraOp_zero`, `MeasureTheory.iteratedVolterraOp_succ`,
  `MeasureTheory.iteratedVolterraOp_same_succ`, `MeasureTheory.iteratedVolterraOp_zero_right`.
* `MeasureTheory.volterraNeumannSolution`, `MeasureTheory.volterraNeumannSolution_def`,
  `MeasureTheory.volterraNeumannSolution_apply`, `MeasureTheory.volterraNeumannSolution_same`.
* `MeasureTheory.IsVolterraSecondKindSolutionOn`,
  `MeasureTheory.isVolterraSecondKindSolutionOn_iff`,
  `MeasureTheory.IsVolterraSecondKindSolutionOn.eq_at_left`,
  `MeasureTheory.IsVolterraSecondKindSolutionOn.mono_right`.
* `MeasureTheory.iteratedVolterraKernel`, `MeasureTheory.iteratedVolterraKernel_def`,
  `MeasureTheory.iteratedVolterraKernel_zero`, `MeasureTheory.iteratedVolterraKernel_succ`,
  `MeasureTheory.iteratedVolterraKernel_same_succ`.
* `MeasureTheory.volterraResolventKernel`, `MeasureTheory.volterraResolventKernel_def`,
  `MeasureTheory.volterraResolventKernel_apply`.
-/

@[expose] public section

open Set intervalIntegral

namespace MeasureTheory

/-! ### 1. Volterra Operators, Iterated Kernels, Resolvent Kernel, and Second-Kind Solutions -/

section OperatorDefs

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- The Volterra integral operator anchored at `a : ℝ` associated with an operator-valued kernel
`K : ℝ → ℝ → E →L[𝕜] E`, acting on `u : ℝ → E` via
`(volterraOp K a u) t = ∫ s in a..t, K t s (u s)`. -/
noncomputable def volterraOp (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (u : ℝ → E) (t : ℝ) : E :=
  ∫ s in a..t, K t s (u s)

/-- Function-level definitional equation for `MeasureTheory.volterraOp`. -/
theorem volterraOp_def (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (u : ℝ → E) :
    volterraOp K a u = fun t ↦ ∫ s in a..t, K t s (u s) := rfl

/-- Pointwise evaluation equation for `MeasureTheory.volterraOp`. -/
theorem volterraOp_apply (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (u : ℝ → E) (t : ℝ) :
    volterraOp K a u t = ∫ s in a..t, K t s (u s) := rfl

@[simp, grind =]
theorem volterraOp_same (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (u : ℝ → E) :
    volterraOp K a u a = 0 := by simp [volterraOp]

@[simp, grind =]
theorem volterraOp_zero_left (a : ℝ) (u : ℝ → E) (t : ℝ) :
    volterraOp (0 : ℝ → ℝ → E →L[𝕜] E) a u t = 0 := by simp [volterraOp]

@[simp, grind =]
theorem volterraOp_zero_right (K : ℝ → ℝ → E →L[𝕜] E) (a t : ℝ) :
    volterraOp K a 0 t = 0 := by simp [volterraOp]

@[simp, grind =]
theorem volterraOp_smul_left {S : Type*} [NormedDivisionRing S] [Module S E] [NormSMulClass S E]
    [SMulCommClass 𝕜 S E] [SMulCommClass ℝ S E]
    (c : S) (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (u : ℝ → E) (t : ℝ) :
    volterraOp (c • K) a u t = c • volterraOp K a u t := by
  simp [volterraOp, intervalIntegral.integral_smul]

@[simp, grind =]
theorem volterraOp_neg_right (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (u : ℝ → E) (t : ℝ) :
    volterraOp K a (-u) t = -volterraOp K a u t := by
  simp [volterraOp, intervalIntegral.integral_neg]

/-- The `n`-fold iterated Volterra integral operator anchored at `a`, defined recursively by
`iteratedVolterraOp K a 0 u = u` and
`iteratedVolterraOp K a (n + 1) u = volterraOp K a (iteratedVolterraOp K a n u)`. -/
noncomputable def iteratedVolterraOp (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) : ℕ → (ℝ → E) → ℝ → E
  | 0, u => u
  | n + 1, u => volterraOp K a (iteratedVolterraOp K a n u)

/-- Recursive definitional characterization of `MeasureTheory.iteratedVolterraOp`. -/
theorem iteratedVolterraOp_def (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (n : ℕ) (u : ℝ → E) :
    iteratedVolterraOp K a n u = Nat.rec u (fun _ ih ↦ volterraOp K a ih) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iteratedVolterraOp, ih]

@[simp, grind =]
theorem iteratedVolterraOp_zero (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (u : ℝ → E) :
    iteratedVolterraOp K a 0 u = u := rfl

@[simp, grind =]
theorem iteratedVolterraOp_succ (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (n : ℕ) (u : ℝ → E) :
    iteratedVolterraOp K a (n + 1) u = volterraOp K a (iteratedVolterraOp K a n u) := rfl

@[simp, grind =]
theorem iteratedVolterraOp_same_succ (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (n : ℕ) (u : ℝ → E) :
    iteratedVolterraOp K a (n + 1) u a = 0 := by simp

@[simp, grind =]
theorem iteratedVolterraOp_zero_right (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (n : ℕ) :
    iteratedVolterraOp K a n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => ext t; simp [ih]

/-- The Volterra Neumann series `u_⋆(t) = ∑' n, iteratedVolterraOp K a n f t` associated with
kernel `K`, initial point `a`, and forcing function `f`. -/
noncomputable def volterraNeumannSolution (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    E :=
  ∑' n : ℕ, iteratedVolterraOp K a n f t

/-- Function-level definitional equation for `MeasureTheory.volterraNeumannSolution`. -/
theorem volterraNeumannSolution_def (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (f : ℝ → E) :
    volterraNeumannSolution K a f = fun t ↦ ∑' n : ℕ, iteratedVolterraOp K a n f t := rfl

/-- Pointwise evaluation equation for `MeasureTheory.volterraNeumannSolution`. -/
theorem volterraNeumannSolution_apply (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    volterraNeumannSolution K a f t = ∑' n : ℕ, iteratedVolterraOp K a n f t := rfl

@[simp, grind =]
theorem volterraNeumannSolution_same (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (f : ℝ → E) :
    volterraNeumannSolution K a f a = f a := by
  rw [volterraNeumannSolution, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp

/-- A function `u : ℝ → E` is a continuous solution of the Volterra integral equation of the
second kind on `[a, b]` with kernel `K` and forcing `f` if `u` is continuous on `[a, b]` and
`u t - volterraOp K a u t = f t` for every `t ∈ [a, b]`. -/
def IsVolterraSecondKindSolutionOn (K : ℝ → ℝ → E →L[𝕜] E) (a b : ℝ) (f u : ℝ → E) : Prop :=
  ContinuousOn u (Icc a b) ∧ ∀ t ∈ Icc a b, u t - volterraOp K a u t = f t

@[simp, grind =]
theorem isVolterraSecondKindSolutionOn_iff {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} {f u : ℝ → E} :
    IsVolterraSecondKindSolutionOn K a b f u ↔
      ContinuousOn u (Icc a b) ∧ ∀ t ∈ Icc a b, u t - volterraOp K a u t = f t := Iff.rfl

/-- At the initial time `a`, any solution of the Volterra equation of the second kind on `[a, b]`
(with `a ≤ b`) agrees with the forcing function `f`. -/
theorem IsVolterraSecondKindSolutionOn.eq_at_left {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ}
    {f u : ℝ → E} (hu : IsVolterraSecondKindSolutionOn K a b f u) (hab : a ≤ b) :
    u a = f a := by
  simpa using hu.2 a ⟨le_rfl, hab⟩

/-- Restriction of a continuous second-kind Volterra solution from `[a, b]` to `[a, c]` for
`c ≤ b`. -/
theorem IsVolterraSecondKindSolutionOn.mono_right {K : ℝ → ℝ → E →L[𝕜] E} {a b c : ℝ}
    {f u : ℝ → E} (hu : IsVolterraSecondKindSolutionOn K a b f u) (hcb : c ≤ b) :
    IsVolterraSecondKindSolutionOn K a c f u :=
  ⟨hu.1.mono (Icc_subset_Icc_right hcb), fun t ht ↦ hu.2 t (Icc_subset_Icc_right hcb ht)⟩

end OperatorDefs

section KernelDefs

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

local instance : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E

@[simp, grind =]
theorem volterraOp_smul_right (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) (c : 𝕜) (u : ℝ → E) (t : ℝ) :
    volterraOp K a (c • u) t = c • volterraOp K a u t := by
  simp [volterraOp, intervalIntegral.integral_smul]

/-- The `n`-th iterated Volterra kernel `K_n : ℝ → ℝ → E →L[𝕜] E`, defined recursively by
`K_0 = K` and `K_{n + 1}(t, s) = ∫ τ in s..t, K t τ ∘L K_n τ s`. -/
noncomputable def iteratedVolterraKernel (K : ℝ → ℝ → E →L[𝕜] E) : ℕ → ℝ → ℝ → E →L[𝕜] E
  | 0 => K
  | n + 1 => fun t s ↦ ∫ τ in s..t, K t τ ∘L iteratedVolterraKernel K n τ s

/-- Recursive definitional characterization of `MeasureTheory.iteratedVolterraKernel`. -/
theorem iteratedVolterraKernel_def (K : ℝ → ℝ → E →L[𝕜] E) (n : ℕ) :
    iteratedVolterraKernel K n = Nat.rec K (fun _ ih t s ↦ ∫ τ in s..t, K t τ ∘L ih τ s) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iteratedVolterraKernel, ih]

@[simp, grind =]
theorem iteratedVolterraKernel_zero (K : ℝ → ℝ → E →L[𝕜] E) :
    iteratedVolterraKernel K 0 = K := rfl

/-- Step recursion for `MeasureTheory.iteratedVolterraKernel`. -/
@[grind =]
theorem iteratedVolterraKernel_succ (K : ℝ → ℝ → E →L[𝕜] E) (n : ℕ) (t s : ℝ) :
    iteratedVolterraKernel K (n + 1) t s =
      ∫ τ in s..t, K t τ ∘L iteratedVolterraKernel K n τ s := rfl

@[simp, grind =]
theorem iteratedVolterraKernel_same_succ (K : ℝ → ℝ → E →L[𝕜] E) (n : ℕ) (t : ℝ) :
    iteratedVolterraKernel K (n + 1) t t = 0 := by
  simp [iteratedVolterraKernel_succ]

/-- The Volterra resolvent kernel `R_K(t, s) = ∑' n, iteratedVolterraKernel K n t s`, taking the
value `0` whenever the operator series fails to converge. -/
noncomputable def volterraResolventKernel (K : ℝ → ℝ → E →L[𝕜] E) (t s : ℝ) : E →L[𝕜] E :=
  ∑' n : ℕ, iteratedVolterraKernel K n t s

/-- Function-level definitional equation for `MeasureTheory.volterraResolventKernel`. -/
theorem volterraResolventKernel_def (K : ℝ → ℝ → E →L[𝕜] E) :
    volterraResolventKernel K = fun t s ↦ ∑' n : ℕ, iteratedVolterraKernel K n t s := rfl

/-- Pointwise evaluation equation for `MeasureTheory.volterraResolventKernel`. -/
theorem volterraResolventKernel_apply (K : ℝ → ℝ → E →L[𝕜] E) (t s : ℝ) :
    volterraResolventKernel K t s = ∑' n : ℕ, iteratedVolterraKernel K n t s := rfl

end KernelDefs

end MeasureTheory
