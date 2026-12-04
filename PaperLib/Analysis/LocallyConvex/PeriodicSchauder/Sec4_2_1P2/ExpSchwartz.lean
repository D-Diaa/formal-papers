/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import TauCeti.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Exponentially Decaying Schwartz Space $\mathcal{S}_E(\mathbb{R}_{>0})$

This module defines the logarithmic pullback, the Euler differential operator
$\theta = t\partial_t$, and the Fréchet space $\mathcal{S}_E(\mathbb{R}_{>0})$
(`ExpSchwartzPosReal`) of smooth complex functions on $\mathbb{R}_{>0}$ whose Euler derivatives
decay faster than every power of $t$ and $t^{-1}$ (equivalently, whose logarithmic pullback
$F(x) = f(e^x)$ has every derivative decaying faster than $e^{-N|x|}$ for every $N \in \mathbb{N}$).

## Main declarations

- `PeriodicSchauder.logPullback`, `PeriodicSchauder.expPushforward`,
  `PeriodicSchauder.eulerDerivC`, `PeriodicSchauder.iteratedDeriv_logPullback_eq`,
  `PeriodicSchauder.iterate_eulerDerivC_expPushforward`
- `PeriodicSchauder.expWeight`, `PeriodicSchauder.expWeight_log`
- `PeriodicSchauder.ExpSchwartzPosReal`, `PeriodicSchauder.ExpSchwartzPosReal.evalPos`,
  `PeriodicSchauder.ExpSchwartzPosReal.seminorm`,
  `PeriodicSchauder.ExpSchwartzPosReal.seminormFamily`,
  `PeriodicSchauder.ExpSchwartzPosReal.withSeminorms`,
  `PeriodicSchauder.ExpSchwartzPosReal.instCompleteSpace`,
  `PeriodicSchauder.ExpSchwartzPosReal.instIsFrechetSpace`,
  `PeriodicSchauder.ExpSchwartzPosReal.eulerDerivCLM`,
  `PeriodicSchauder.ExpSchwartzPosReal.mulScaleCLM`,
  `PeriodicSchauder.ExpSchwartzPosReal.ofCompactSupport`

## Source correspondence

- Section 4.2.1 (part 2/2): Fréchet space $\mathcal{S}_E(\mathbb{R}_{>0})$, Euler operator
  $t\partial_t$, and multiplicative dilation operators.
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal NNReal Real Topology
  Uniformity

namespace PeriodicSchauder

/-! ### 1. Logarithmic pullback and Euler differential operator $t \partial_t$ -/

section LogPullbackAndEuler

/-- Logarithmic pullback of `f : ℝ → ℂ` along `Real.exp`: `(logPullback f) x = f (Real.exp x)`. -/
def logPullback (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f (Real.exp x)

lemma logPullback_def (f : ℝ → ℂ) (x : ℝ) : logPullback f x = f (Real.exp x) := rfl

@[simp, grind =]
lemma logPullback_apply (f : ℝ → ℂ) (x : ℝ) : logPullback f x = f (Real.exp x) := rfl

/-- Multiplicative pushforward of `F : ℝ → ℂ` along `Real.log` onto `(0, ∞)` (extended by `0`). -/
def expPushforward (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0 < t then F (Real.log t) else 0

lemma expPushforward_def (F : ℝ → ℂ) (t : ℝ) :
    expPushforward F t = if 0 < t then F (Real.log t) else 0 := rfl

@[simp, grind =]
lemma expPushforward_of_pos (F : ℝ → ℂ) {t : ℝ} (ht : 0 < t) :
    expPushforward F t = F (Real.log t) := by
  simp [expPushforward, ht]

lemma expPushforward_exp (F : ℝ → ℂ) (x : ℝ) :
    expPushforward F (Real.exp x) = F x := by
  simp [expPushforward, Real.exp_pos x, Real.log_exp]

lemma logPullback_expPushforward (F : ℝ → ℂ) (x : ℝ) :
    logPullback (expPushforward F) x = F x := by
  simp [logPullback, expPushforward, Real.exp_pos x, Real.log_exp]

lemma expPushforward_logPullback (f : ℝ → ℂ) {t : ℝ} (ht : 0 < t) :
    expPushforward (logPullback f) t = f t := by
  simp [expPushforward, logPullback, ht, Real.exp_log ht]

/-- The complex-valued Euler differential operator $(t \partial_t f)(t) = t \cdot f'(t)$ on `ℝ`. -/
def eulerDerivC (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) * deriv f t

lemma eulerDerivC_def (f : ℝ → ℂ) (t : ℝ) : eulerDerivC f t = (t : ℂ) * deriv f t := rfl

@[simp, grind =]
lemma eulerDerivC_apply (f : ℝ → ℂ) (t : ℝ) : eulerDerivC f t = (t : ℂ) * deriv f t := rfl

/-- On `(0, ∞)`, differentiating `logPullback f` yields `logPullback (eulerDerivC f)`. -/
theorem deriv_logPullback {f : ℝ → ℂ} (hf : DifferentiableOn ℝ f (Ioi 0)) (x : ℝ) :
    deriv (logPullback f) x = logPullback (eulerDerivC f) x := by
  have hx : Real.exp x ∈ Ioi (0 : ℝ) := Real.exp_pos x
  have hdiff : DifferentiableAt ℝ f (Real.exp x) :=
    hf.differentiableAt (Ioi_mem_nhds hx)
  have hcomp : HasDerivAt (fun y : ℝ ↦ f (Real.exp y))
      (Real.exp x • deriv f (Real.exp x)) x :=
    hdiff.hasDerivAt.scomp x (Real.hasDerivAt_exp x)
  rw [show logPullback f = fun y : ℝ ↦ f (Real.exp y) from rfl, hcomp.deriv,
    Complex.real_smul, logPullback_apply, eulerDerivC_apply]

/-- On `(0, ∞)`, `eulerDerivC` preserves `ContDiffOn ℝ ∞ · (Ioi 0)`. -/
theorem contDiffOn_eulerDerivC {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (eulerDerivC f) (Ioi 0) :=
  Complex.ofRealCLM.contDiff.contDiffOn.mul (hf.deriv_of_isOpen isOpen_Ioi (by simp))

/-- Iterates of `eulerDerivC` preserve `ContDiffOn ℝ ∞ · (Ioi 0)`. -/
theorem contDiffOn_iterate_eulerDerivC (k : ℕ) {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (eulerDerivC^[k] f) (Ioi 0) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_eulerDerivC ih

/-- Iterated logarithmic pullback identity:
`iteratedDeriv k (logPullback f) = logPullback (eulerDerivC^[k] f)`. -/
theorem iteratedDeriv_logPullback_eq {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (k : ℕ) :
    iteratedDeriv k (logPullback f) = logPullback (eulerDerivC^[k] f) := by
  induction k with
  | zero =>
    ext x
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    rw [Function.iterate_succ_apply']
    exact deriv_logPullback
      ((contDiffOn_iterate_eulerDerivC k hf).differentiableOn (by simp)) x

/-- For `F : ℝ → ℂ` smooth on `ℝ`, `expPushforward F` is smooth on `(0, ∞)`. -/
theorem contDiffOn_expPushforward {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiffOn ℝ ∞ (expPushforward F) (Ioi 0) := by
  have hlog : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
    fun _ hx ↦ ((Real.contDiffAt_log (n := (∞ : WithTop ℕ∞))).mpr (ne_of_gt hx)).contDiffWithinAt
  have hcomp : ContDiffOn ℝ ∞ (fun t ↦ F (Real.log t)) (Ioi 0) := hF.comp_contDiffOn hlog
  exact hcomp.congr fun t ht ↦ expPushforward_of_pos F ht

/-- Evaluating iterated Euler derivatives on `expPushforward F` at `t > 0`. -/
theorem iterate_eulerDerivC_expPushforward {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (k : ℕ)
    {t : ℝ} (ht : 0 < t) :
    eulerDerivC^[k] (expPushforward F) t = iteratedDeriv k F (Real.log t) := by
  have h1 := congrFun (iteratedDeriv_logPullback_eq (contDiffOn_expPushforward hF) k) (Real.log t)
  have h2 : logPullback (expPushforward F) = F := funext (logPullback_expPushforward F)
  rw [h2] at h1
  simpa [logPullback_apply, Real.exp_log ht] using h1.symm

/-- Multiplicative scaling commutes with `eulerDerivC` on `(0, ∞)`. -/
theorem eulerDerivC_comp_mul_left {f : ℝ → ℂ} (hf : DifferentiableOn ℝ f (Ioi 0))
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    eulerDerivC (fun s ↦ f (c * s)) t = eulerDerivC f (c * t) := by
  have hdiff : DifferentiableAt ℝ f (c * t) :=
    hf.differentiableAt (Ioi_mem_nhds (mul_pos hc ht))
  have hmul : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (c * s)) (c • deriv f (c * t)) t :=
    hdiff.hasDerivAt.scomp t hmul
  rw [eulerDerivC_apply, eulerDerivC_apply, hcomp.deriv, Complex.real_smul]
  push_cast
  ring

/-- Iterates of `eulerDerivC` commute with multiplicative scaling on `(0, ∞)`. -/
theorem iterate_eulerDerivC_comp_mul_left (k : ℕ) {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    eulerDerivC^[k] (fun s ↦ f (c * s)) t = (eulerDerivC^[k] f) (c * t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hcongr : (fun s ↦ eulerDerivC^[k] (fun u ↦ f (c * u)) s) =ᶠ[𝓝 t]
        (fun s ↦ (eulerDerivC^[k] f) (c * s)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ ih hs
    rw [eulerDerivC_apply, hcongr.deriv_eq, ← eulerDerivC_apply]
    exact eulerDerivC_comp_mul_left
      ((contDiffOn_iterate_eulerDerivC k hf).differentiableOn (by simp)) hc ht

end LogPullbackAndEuler

/-! ### 2. Exponential weights and $\mathcal{S}_E(\mathbb{R}_{>0})$ -/

section ExpSchwartzDef

/-- Exponential weight `expWeight N x = Real.exp (N * |x|)` on `ℝ`. -/
def expWeight (N : ℕ) (x : ℝ) : ℝ :=
  Real.exp ((N : ℝ) * |x|)

lemma expWeight_def (N : ℕ) (x : ℝ) : expWeight N x = Real.exp ((N : ℝ) * |x|) := rfl

@[simp, grind =]
lemma expWeight_zero (x : ℝ) : expWeight 0 x = 1 := by
  simp [expWeight]

lemma expWeight_pos (N : ℕ) (x : ℝ) : 0 < expWeight N x :=
  Real.exp_pos _

lemma one_le_expWeight (N : ℕ) (x : ℝ) : 1 ≤ expWeight N x := by
  rw [expWeight, Real.one_le_exp_iff]
  positivity

lemma expWeight_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (x : ℝ) :
    expWeight N₁ x ≤ expWeight N₂ x := by
  unfold expWeight
  gcongr

lemma expWeight_add_le (N : ℕ) (x y : ℝ) :
    expWeight N (x + y) ≤ expWeight N x * expWeight N y := by
  rw [expWeight, expWeight, expWeight, ← Real.exp_add, ← mul_add]
  gcongr
  exact abs_add_le x y

/-- Multiplicative form of the exponential weight: for `t > 0`,
`expWeight N (Real.log t) = max (t ^ N) (t⁻¹ ^ N)`. -/
lemma expWeight_log {t : ℝ} (ht : 0 < t) (N : ℕ) :
    expWeight N (Real.log t) = max (t ^ N) (t⁻¹ ^ N) := by
  rw [expWeight]
  by_cases h1 : 1 ≤ t
  · have hlog : 0 ≤ Real.log t := Real.log_nonneg h1
    rw [abs_of_nonneg hlog, mul_comm, Real.exp_mul, Real.exp_log ht, Real.rpow_natCast]
    have hinv : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ h1).trans h1
    rw [max_eq_left (pow_le_pow_left₀ (inv_nonneg.mpr ht.le) hinv N)]
  · push Not at h1
    have hlog : Real.log t < 0 := Real.log_neg ht h1
    rw [abs_of_neg hlog, mul_neg, mul_comm, Real.exp_neg, Real.exp_mul, Real.exp_log ht,
      Real.rpow_natCast, ← inv_pow]
    have hle : t ≤ t⁻¹ := h1.le.trans ((one_le_inv₀ ht).mpr h1.le)
    rw [max_eq_right (pow_le_pow_left₀ ht.le hle N)]

/-- The **exponentially decaying Schwartz space** $\mathcal{S}_E(\mathbb{R}_{>0})$ consists of
smooth functions $f : \mathbb{R}_{>0} \to \mathbb{C}$ represented via their logarithmic pullback
$F(x) = f(e^x) : \mathbb{R} \to \mathbb{C}$ such that $F \in C^\infty(\mathbb{R}, \mathbb{C})$ and
for every $N, k \in \mathbb{N}$ there exists $C \in \mathbb{R}$ with
$e^{N |x|} \|F^{(k)}(x)\| \le C$ for all $x \in \mathbb{R}$ (equivalently
$\max(t^N, t^{-N}) \|(t \partial_t)^k f(t)\| \le C$ for all $t > 0$). -/
@[ext]
structure ExpSchwartzPosReal where
  /-- The logarithmic pullback $F(x) = f(e^x)$ on $\mathbb{R}$. -/
  logFun : ℝ → ℂ
  /-- Smoothness of the logarithmic pullback on $\mathbb{R}$. -/
  smooth' : ContDiff ℝ ∞ logFun
  /-- Rapid exponential decay of all derivatives of the logarithmic pullback. -/
  decay' : ∀ N k : ℕ, ∃ C : ℝ, ∀ x : ℝ, expWeight N x * ‖iteratedDeriv k logFun x‖ ≤ C

namespace ExpSchwartzPosReal

/-- Evaluation on $\mathbb{R}_{>0}$ (extended by `0` on `t ≤ 0`):
`f.evalPos t = f.logFun (Real.log t)` for `t > 0`. -/
def evalPos (f : ExpSchwartzPosReal) (t : ℝ) : ℂ :=
  expPushforward f.logFun t

lemma evalPos_def (f : ExpSchwartzPosReal) (t : ℝ) :
    f.evalPos t = expPushforward f.logFun t := rfl

@[simp, grind =]
lemma evalPos_of_pos (f : ExpSchwartzPosReal) {t : ℝ} (ht : 0 < t) :
    f.evalPos t = f.logFun (Real.log t) :=
  expPushforward_of_pos f.logFun ht

@[simp, grind =]
lemma evalPos_exp (f : ExpSchwartzPosReal) (x : ℝ) :
    f.evalPos (Real.exp x) = f.logFun x :=
  logPullback_expPushforward f.logFun x

lemma smooth (f : ExpSchwartzPosReal) (n : ℕ∞) : ContDiff ℝ n f.logFun :=
  f.smooth'.of_le (mod_cast le_top)

lemma contDiffOn_evalPos (f : ExpSchwartzPosReal) : ContDiffOn ℝ ∞ f.evalPos (Ioi 0) :=
  contDiffOn_expPushforward f.smooth'

lemma iterate_eulerDerivC_evalPos (f : ExpSchwartzPosReal) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    eulerDerivC^[k] f.evalPos t = iteratedDeriv k f.logFun (Real.log t) :=
  iterate_eulerDerivC_expPushforward f.smooth' k ht

lemma decay (f : ExpSchwartzPosReal) (N k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, expWeight N x * ‖iteratedDeriv k f.logFun x‖ ≤ C := by
  obtain ⟨C, hC⟩ := f.decay' N k
  exact ⟨max C 1, by positivity, fun x ↦ (hC x).trans (le_max_left _ _)⟩

/-- Multiplicative-variable decay bound: for all `t > 0`,
`max (t ^ N) (t⁻¹ ^ N) * ‖(t ∂_t)^k f(t)‖ ≤ C`. -/
lemma decay_pos (f : ExpSchwartzPosReal) (N k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      max (t ^ N) (t⁻¹ ^ N) * ‖eulerDerivC^[k] f.evalPos t‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := f.decay N k
  refine ⟨C, hCpos, fun t ht ↦ ?_⟩
  rw [← expWeight_log ht N, f.iterate_eulerDerivC_evalPos k ht]
  exact hC (Real.log t)

private lemma bounds_nonempty (N k : ℕ) (f : ExpSchwartzPosReal) :
    {c : ℝ | 0 ≤ c ∧ ∀ x : ℝ, expWeight N x * ‖iteratedDeriv k f.logFun x‖ ≤ c}.Nonempty := by
  obtain ⟨C, hCpos, hC⟩ := f.decay N k
  exact ⟨C, hCpos.le, hC⟩

private lemma bounds_bddBelow (N k : ℕ) (f : ExpSchwartzPosReal) :
    BddBelow {c : ℝ | 0 ≤ c ∧ ∀ x : ℝ, expWeight N x * ‖iteratedDeriv k f.logFun x‖ ≤ c} :=
  ⟨0, fun _ hc ↦ hc.1⟩

/-- Raw seminorm value `sup_{x ∈ ℝ} exp(N |x|) ‖F^{(k)}(x)‖`. -/
def seminormVal (N k : ℕ) (f : ExpSchwartzPosReal) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ x : ℝ, expWeight N x * ‖iteratedDeriv k f.logFun x‖ ≤ c}

lemma seminormVal_nonneg (N k : ℕ) (f : ExpSchwartzPosReal) : 0 ≤ seminormVal N k f :=
  le_csInf (bounds_nonempty N k f) fun _ hc ↦ hc.1

lemma le_seminormVal (N k : ℕ) (f : ExpSchwartzPosReal) (x : ℝ) :
    expWeight N x * ‖iteratedDeriv k f.logFun x‖ ≤ seminormVal N k f :=
  le_csInf (bounds_nonempty N k f) fun _ hc ↦ hc.2 x

lemma seminormVal_le_bound (N k : ℕ) (f : ExpSchwartzPosReal) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : ℝ, expWeight N x * ‖iteratedDeriv k f.logFun x‖ ≤ M) :
    seminormVal N k f ≤ M :=
  csInf_le (bounds_bddBelow N k f) ⟨hM0, hM⟩

instance instZero : Zero ExpSchwartzPosReal where
  zero :=
    { logFun := 0
      smooth' := contDiff_const
      decay' := fun _ _ ↦ ⟨0, fun x ↦ by simp⟩ }

@[simp, grind =]
lemma logFun_zero : (0 : ExpSchwartzPosReal).logFun = 0 := rfl

@[simp, grind =]
lemma evalPos_zero (t : ℝ) : (0 : ExpSchwartzPosReal).evalPos t = 0 := by
  simp [evalPos, expPushforward]

instance instAdd : Add ExpSchwartzPosReal where
  add f g :=
    { logFun := f.logFun + g.logFun
      smooth' := f.smooth'.add g.smooth'
      decay' := fun N k ↦
        ⟨seminormVal N k f + seminormVal N k g, fun x ↦ by
          have hadd : iteratedDeriv k (f.logFun + g.logFun) x =
              iteratedDeriv k f.logFun x + iteratedDeriv k g.logFun x :=
            iteratedDeriv_add (𝕜 := ℝ) (n := k) ((f.smooth k).contDiffAt) ((g.smooth k).contDiffAt)
          rw [hadd]
          calc expWeight N x * ‖iteratedDeriv k f.logFun x + iteratedDeriv k g.logFun x‖
              ≤ expWeight N x * (‖iteratedDeriv k f.logFun x‖ + ‖iteratedDeriv k g.logFun x‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (expWeight_pos N x).le
            _ = expWeight N x * ‖iteratedDeriv k f.logFun x‖ +
                  expWeight N x * ‖iteratedDeriv k g.logFun x‖ := mul_add _ _ _
            _ ≤ seminormVal N k f + seminormVal N k g :=
                add_le_add (le_seminormVal N k f x) (le_seminormVal N k g x)⟩ }

@[simp, grind =]
lemma logFun_add (f g : ExpSchwartzPosReal) : (f + g).logFun = f.logFun + g.logFun := rfl

instance instNeg : Neg ExpSchwartzPosReal where
  neg f :=
    { logFun := -f.logFun
      smooth' := f.smooth'.neg
      decay' := fun N k ↦
        ⟨seminormVal N k f, fun x ↦ by
          rw [iteratedDeriv_neg, norm_neg]
          exact le_seminormVal N k f x⟩ }

@[simp, grind =]
lemma logFun_neg (f : ExpSchwartzPosReal) : (-f).logFun = -f.logFun := rfl

instance instSub : Sub ExpSchwartzPosReal where
  sub f g := f + (-g)

@[simp, grind =]
lemma logFun_sub (f g : ExpSchwartzPosReal) : (f - g).logFun = f.logFun - g.logFun := by
  change f.logFun + (-g.logFun) = f.logFun - g.logFun
  rw [sub_eq_add_neg]

instance instSMulComplex : SMul ℂ ExpSchwartzPosReal where
  smul c f :=
    { logFun := c • f.logFun
      smooth' := f.smooth'.const_smul c
      decay' := fun N k ↦
        ⟨‖c‖ * seminormVal N k f, fun x ↦ by
          rw [iteratedDeriv_const_smul_field, norm_smul]
          calc expWeight N x * (‖c‖ * ‖iteratedDeriv k f.logFun x‖)
              = ‖c‖ * (expWeight N x * ‖iteratedDeriv k f.logFun x‖) := by ring
            _ ≤ ‖c‖ * seminormVal N k f := by gcongr; exact le_seminormVal N k f x⟩ }

instance instSMulReal : SMul ℝ ExpSchwartzPosReal where
  smul r f := (r : ℂ) • f

@[simp, grind =]
lemma logFun_smul (c : ℂ) (f : ExpSchwartzPosReal) : (c • f).logFun = c • f.logFun := rfl

@[simp, grind =]
lemma logFun_real_smul (r : ℝ) (f : ExpSchwartzPosReal) : (r • f).logFun = r • f.logFun := by
  ext x
  change (r : ℂ) * f.logFun x = r • f.logFun x
  rw [Complex.real_smul]

instance instAddCommGroup : AddCommGroup ExpSchwartzPosReal where
  add_assoc a b c := by ext x; simp [add_assoc]
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; simp
  add_comm a b := by ext x; simp [add_comm]
  sub_eq_add_neg _ _ := rfl

instance instModuleComplex : Module ℂ ExpSchwartzPosReal where
  one_smul a := by ext x; simp
  mul_smul c₁ c₂ a := by ext x; simp [mul_assoc]
  smul_zero c := by ext x; simp
  smul_add c a b := by ext x; simp [mul_add]
  add_smul c₁ c₂ a := by ext x; simp [add_mul]
  zero_smul a := by ext x; simp

instance instModuleReal : Module ℝ ExpSchwartzPosReal where
  one_smul a := by ext x; simp
  mul_smul r₁ r₂ a := by ext x; simp [mul_assoc]
  smul_zero r := by ext x; simp
  smul_add r a b := by ext x; simp [smul_add]
  add_smul r₁ r₂ a := by ext x; simp [add_mul, Complex.real_smul]
  zero_smul a := by ext x; simp

instance instIsScalarTower : IsScalarTower ℝ ℂ ExpSchwartzPosReal where
  smul_assoc r c a := by
    ext x
    simp [Complex.real_smul, mul_assoc]

/-- The `(N, k)`-th generating `ℂ`-seminorm on `ExpSchwartzPosReal`:
`seminorm N k f = sup_{x ∈ ℝ} exp(N |x|) ‖F^{(k)}(x)‖`. -/
def seminorm (N k : ℕ) : Seminorm ℂ ExpSchwartzPosReal :=
  Seminorm.ofSMulLE (seminormVal N k)
    (le_antisymm (seminormVal_le_bound N k 0 le_rfl fun x ↦ by simp) (seminormVal_nonneg N k 0))
    (fun f g ↦ seminormVal_le_bound N k (f + g)
      (add_nonneg (seminormVal_nonneg N k f) (seminormVal_nonneg N k g)) fun x ↦ by
        have hadd : iteratedDeriv k (f + g).logFun x =
            iteratedDeriv k f.logFun x + iteratedDeriv k g.logFun x :=
          iteratedDeriv_add (𝕜 := ℝ) (n := k) ((f.smooth k).contDiffAt) ((g.smooth k).contDiffAt)
        rw [hadd]
        calc expWeight N x * ‖iteratedDeriv k f.logFun x + iteratedDeriv k g.logFun x‖
            ≤ expWeight N x * (‖iteratedDeriv k f.logFun x‖ + ‖iteratedDeriv k g.logFun x‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (expWeight_pos N x).le
          _ = expWeight N x * ‖iteratedDeriv k f.logFun x‖ +
                expWeight N x * ‖iteratedDeriv k g.logFun x‖ := mul_add _ _ _
          _ ≤ seminormVal N k f + seminormVal N k g :=
              add_le_add (le_seminormVal N k f x) (le_seminormVal N k g x))
    (fun c f ↦ seminormVal_le_bound N k (c • f)
      (mul_nonneg (norm_nonneg c) (seminormVal_nonneg N k f)) fun x ↦ by
        rw [logFun_smul, iteratedDeriv_const_smul_field, norm_smul]
        calc expWeight N x * (‖c‖ * ‖iteratedDeriv k f.logFun x‖)
            = ‖c‖ * (expWeight N x * ‖iteratedDeriv k f.logFun x‖) := by ring
          _ ≤ ‖c‖ * seminormVal N k f := by gcongr; exact le_seminormVal N k f x)

lemma seminorm_apply (N k : ℕ) (f : ExpSchwartzPosReal) :
    seminorm N k f = seminormVal N k f := rfl

lemma le_seminorm (N k : ℕ) (f : ExpSchwartzPosReal) (x : ℝ) :
    expWeight N x * ‖iteratedDeriv k f.logFun x‖ ≤ seminorm N k f :=
  le_seminormVal N k f x

lemma seminorm_le_bound (N k : ℕ) (f : ExpSchwartzPosReal) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : ℝ, expWeight N x * ‖iteratedDeriv k f.logFun x‖ ≤ M) :
    seminorm N k f ≤ M :=
  seminormVal_le_bound N k f hM0 hM

lemma seminorm_mono_left {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (k : ℕ) (f : ExpSchwartzPosReal) :
    seminorm N₁ k f ≤ seminorm N₂ k f :=
  seminorm_le_bound N₁ k f (apply_nonneg _ _) fun x ↦
    (mul_le_mul_of_nonneg_right (expWeight_mono h x) (norm_nonneg _)).trans
      (le_seminorm N₂ k f x)

/-- Countable generating `ℂ`-seminorm family on `ExpSchwartzPosReal`. -/
def seminormFamily : SeminormFamily ℂ ExpSchwartzPosReal (ℕ × ℕ) :=
  fun p ↦ seminorm p.1 p.2

@[simp, grind =]
lemma seminormFamily_apply (p : ℕ × ℕ) : seminormFamily p = seminorm p.1 p.2 := rfl

/-- Countable generating `ℝ`-seminorm family on `ExpSchwartzPosReal`. -/
def seminormFamilyReal : SeminormFamily ℝ ExpSchwartzPosReal (ℕ × ℕ) :=
  fun p ↦ (seminorm p.1 p.2).restrictScalars ℝ

instance instTopologicalSpace : TopologicalSpace ExpSchwartzPosReal :=
  seminormFamily.moduleFilterBasis.topology'

instance instIsTopologicalAddGroup : IsTopologicalAddGroup ExpSchwartzPosReal :=
  seminormFamily.addGroupFilterBasis.isTopologicalAddGroup

instance instUniformSpace : UniformSpace ExpSchwartzPosReal :=
  fast_instance% seminormFamily.addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup ExpSchwartzPosReal :=
  seminormFamily.addGroupFilterBasis.isUniformAddGroup

/-- The topology on `ExpSchwartzPosReal` is generated by `seminormFamily`. -/
theorem withSeminorms : WithSeminorms seminormFamily :=
  ⟨rfl⟩

/-- The topology on `ExpSchwartzPosReal` is also generated by `seminormFamilyReal`. -/
theorem withSeminorms_real : WithSeminorms seminormFamilyReal := by
  have hC := withSeminorms
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hC ⊢
  rw [hC]
  rfl

instance instContinuousSMulComplex : ContinuousSMul ℂ ExpSchwartzPosReal :=
  seminormFamily.moduleFilterBasis.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ ExpSchwartzPosReal :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ ExpSchwartzPosReal :=
  withSeminorms_real.toLocallyConvexSpace

instance instPolynormableSpaceComplex : PolynormableSpace ℂ ExpSchwartzPosReal :=
  withSeminorms.toPolynormableSpace

instance instFirstCountableTopology : FirstCountableTopology ExpSchwartzPosReal :=
  withSeminorms.firstCountableTopology

instance instT1Space : T1Space ExpSchwartzPosReal := by
  refine withSeminorms.T1_of_separating fun f hf ↦ ?_
  have hex : ∃ x : ℝ, f.logFun x ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (ExpSchwartzPosReal.ext (funext h))
  obtain ⟨x, hx⟩ := hex
  refine ⟨(0, 0), ne_of_gt ?_⟩
  have h0 := le_seminorm 0 0 f x
  rw [expWeight_zero, one_mul, iteratedDeriv_zero] at h0
  exact (norm_pos_iff.mpr hx).trans_le h0

instance instT2Space : T2Space ExpSchwartzPosReal :=
  inferInstance

/-- The weighted `k`-th derivative as a bounded continuous function `ℝ →ᵇ ℂ`. -/
private def weightedDerivBCF (N k : ℕ) (f : ExpSchwartzPosReal) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ (expWeight N x : ℂ) * iteratedDeriv k f.logFun x,
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_abs))).mul
        ((f.smooth k).continuous_iteratedDeriv k le_rfl)⟩
    (2 * seminorm N k f) fun x y ↦ by
      rw [dist_eq_norm]
      have hpt : ∀ z : ℝ, ‖(expWeight N z : ℂ) * iteratedDeriv k f.logFun z‖ ≤
          seminorm N k f := fun z ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (expWeight_pos N z).le]
        exact le_seminorm N k f z
      calc ‖(expWeight N x : ℂ) * iteratedDeriv k f.logFun x -
              (expWeight N y : ℂ) * iteratedDeriv k f.logFun y‖
          ≤ ‖(expWeight N x : ℂ) * iteratedDeriv k f.logFun x‖ +
              ‖(expWeight N y : ℂ) * iteratedDeriv k f.logFun y‖ := norm_sub_le _ _
        _ ≤ seminorm N k f + seminorm N k f := add_le_add (hpt x) (hpt y)
        _ = 2 * seminorm N k f := by ring

private lemma norm_weightedDerivBCF (N k : ℕ) (f : ExpSchwartzPosReal) :
    ‖weightedDerivBCF N k f‖ = seminorm N k f := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (apply_nonneg _ _)]
    intro x
    change ‖(expWeight N x : ℂ) * iteratedDeriv k f.logFun x‖ ≤ seminorm N k f
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (expWeight_pos N x).le]
    exact le_seminorm N k f x
  · refine seminorm_le_bound N k f (norm_nonneg _) fun x ↦ ?_
    have hx := (weightedDerivBCF N k f).norm_coe_le_norm x
    change ‖(expWeight N x : ℂ) * iteratedDeriv k f.logFun x‖ ≤ _ at hx
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (expWeight_pos N x).le] at hx

private def weightedDerivPiLM :
    ExpSchwartzPosReal →ₗ[ℂ] ∀ _ : ℕ × ℕ, ℝ →ᵇ ℂ where
  toFun f p := weightedDerivBCF p.1 p.2 f
  map_add' f g := funext fun ⟨N, k⟩ ↦ by
    ext x
    change (expWeight N x : ℂ) * iteratedDeriv k (f + g).logFun x =
      (expWeight N x : ℂ) * iteratedDeriv k f.logFun x +
        (expWeight N x : ℂ) * iteratedDeriv k g.logFun x
    rw [logFun_add, iteratedDeriv_add (𝕜 := ℝ) (n := k) ((f.smooth k).contDiffAt)
      ((g.smooth k).contDiffAt), mul_add]
  map_smul' c f := funext fun ⟨N, k⟩ ↦ by
    ext x
    change (expWeight N x : ℂ) * iteratedDeriv k (c • f).logFun x =
      c * ((expWeight N x : ℂ) * iteratedDeriv k f.logFun x)
    rw [logFun_smul, iteratedDeriv_const_smul_field, smul_eq_mul]
    ring

private theorem isUniformInducing_weightedDerivPiLM :
    IsUniformInducing weightedDerivPiLM := by
  have hpi := (withSeminorms_pi (𝕜 := ℂ) (E := fun _ : ℕ × ℕ ↦ ℝ →ᵇ ℂ)
    fun _ ↦ norm_withSeminorms ℂ _).congr_equiv (Equiv.sigmaPUnit (ℕ × ℕ)).symm
  have hnhds : 𝓝 (0 : ExpSchwartzPosReal) =
      (𝓝 (0 : ∀ _ : ℕ × ℕ, ℝ →ᵇ ℂ)).comap weightedDerivPiLM := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 withSeminorms,
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    refine iInf_congr fun ⟨N, k⟩ ↦ ?_
    rw [Filter.comap_comap]
    congr 1
    ext f
    exact (norm_weightedDerivBCF N k f).symm
  rw [isUniformInducing_iff_uniformSpace]
  apply UniformSpace.ext
  change Filter.comap (Prod.map weightedDerivPiLM weightedDerivPiLM) (𝓤 _) = 𝓤 ExpSchwartzPosReal
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap, hnhds,
    Filter.comap_comap]
  congr 1
  funext ⟨f, g⟩
  exact (map_sub weightedDerivPiLM g f).symm

/-- Completeness of `ExpSchwartzPosReal`. -/
instance instCompleteSpace : CompleteSpace ExpSchwartzPosReal := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  have huni := isUniformInducing_weightedDerivPiLM
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hunif (N k : ℕ) :
      TendstoUniformly (fun f : ExpSchwartzPosReal ↦ ⇑(weightedDerivBCF N k f)) (g (N, k)) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg (N, k))
  have hderiv (k : ℕ) :
      TendstoUniformly (fun f : ExpSchwartzPosReal ↦ iteratedDeriv k f.logFun) (g (0, k)) l :=
    (tendstoUniformly_congr (Eventually.of_forall fun f ↦ by
      ext x; change (expWeight 0 x : ℂ) * iteratedDeriv k f.logFun x = _; simp)).1 (hunif 0 k)
  let F : ℝ → ℂ := fun x ↦ g (0, 0) x
  have hF_deriv (k : ℕ) (x : ℝ) : HasDerivAt (fun y ↦ g (0, k) y) (g (0, k + 1) x) x :=
    hasDerivAt_of_tendstoUniformly (hderiv (k + 1))
      (Eventually.of_forall fun f y ↦ by
        have hd : DifferentiableAt ℝ (iteratedDeriv k f.logFun) y :=
          ((f.smooth (k + 1)).differentiable_iteratedDeriv k (by norm_cast; omega)).differentiableAt
        rw [iteratedDeriv_succ]
        exact hd.hasDerivAt)
      (fun y ↦ (hderiv k).tendsto_at y) x
  have hF_iter (k : ℕ) : iteratedDeriv k F = fun x ↦ g (0, k) x := by
    induction k with
    | zero => ext x; simp [F]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      ext x
      exact (hF_deriv k x).deriv
  have hF_smooth : ContDiff ℝ ∞ F := by
    have hstep : ∀ n : ℕ, ∀ k : ℕ, ContDiff ℝ n (fun x ↦ g (0, k) x) := by
      intro n
      induction n with
      | zero => intro k; exact contDiff_zero.2 (g (0, k)).continuous
      | succ n ih =>
        intro k
        rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
          contDiff_succ_iff_deriv]
        refine ⟨fun x ↦ (hF_deriv k x).differentiableAt, by simp, ?_⟩
        have hderiv_eq : deriv (fun x ↦ g (0, k) x) = fun x ↦ g (0, k + 1) x :=
          funext fun x ↦ (hF_deriv k x).deriv
        rw [hderiv_eq]
        exact ih (k + 1)
    rw [contDiff_infty]
    intro n
    exact hstep n 0
  have hcompat (N k : ℕ) (x : ℝ) : (expWeight N x : ℂ) * iteratedDeriv k F x = g (N, k) x := by
    rw [hF_iter k]
    exact tendsto_nhds_unique (tendsto_const_nhds.mul ((hderiv k).tendsto_at x))
      ((hunif N k).tendsto_at x)
  let f₀ : ExpSchwartzPosReal :=
    { logFun := F
      smooth' := hF_smooth
      decay' := fun N k ↦ ⟨‖g (N, k)‖, fun x ↦ by
        have hle := (g (N, k)).norm_coe_le_norm x
        rwa [← hcompat N k x, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (expWeight_pos N x).le] at hle⟩ }
  have hf₀ : weightedDerivPiLM f₀ = g := funext fun ⟨N, k⟩ ↦ by
    ext x; exact hcompat N k x
  exact ⟨f₀, huni.isInducing.tendsto_nhds_iff.2 (hf₀ ▸ hg)⟩

/-- `ExpSchwartzPosReal` is a Fréchet space over `ℂ`. -/
instance instIsFrechetSpace : IsFrechetSpace ℂ ExpSchwartzPosReal :=
  IsFrechetSpace.of_withSeminorms withSeminorms

/-- `ExpSchwartzPosReal` is barrelled over `ℂ`. -/
instance instBarrelledSpace : BarrelledSpace ℂ ExpSchwartzPosReal :=
  IsFrechetSpace.barrelledSpace

/-- The Euler differential operator $t \partial_t$ as a continuous linear endomorphism of
`ExpSchwartzPosReal`. -/
def eulerDerivCLM : ExpSchwartzPosReal →L[ℂ] ExpSchwartzPosReal :=
  let L : ExpSchwartzPosReal →ₗ[ℂ] ExpSchwartzPosReal :=
    { toFun := fun f ↦
        { logFun := deriv f.logFun
          smooth' := (contDiff_infty_iff_deriv.mp f.smooth').2
          decay' := fun N k ↦
            ⟨seminorm N (k + 1) f, fun x ↦ by
              rw [← iteratedDeriv_succ']
              exact le_seminorm N (k + 1) f x⟩ }
      map_add' := fun f g ↦ by
        ext x
        exact deriv_add ((f.smooth 1).differentiable one_ne_zero x)
          ((g.smooth 1).differentiable one_ne_zero x)
      map_smul' := fun c f ↦ by
        ext x
        exact deriv_const_smul c ((f.smooth 1).differentiable one_ne_zero x) }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms L fun ⟨N, k⟩ ↦
      ⟨{(N, k + 1)}, 1, fun f ↦ by
        simp only [Finset.sup_singleton, one_smul, seminormFamily]
        refine seminorm_le_bound N k (L f) (apply_nonneg _ _) fun x ↦ ?_
        change expWeight N x * ‖iteratedDeriv k (deriv f.logFun) x‖ ≤ seminorm N (k + 1) f
        rw [← iteratedDeriv_succ']
        exact le_seminorm N (k + 1) f x⟩ }

@[simp, grind =]
lemma logFun_eulerDerivCLM (f : ExpSchwartzPosReal) :
    (eulerDerivCLM f).logFun = deriv f.logFun := rfl

lemma logFun_iterate_eulerDerivCLM (k : ℕ) (f : ExpSchwartzPosReal) :
    (eulerDerivCLM^[k] f).logFun = iteratedDeriv k f.logFun := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', logFun_eulerDerivCLM, ih, iteratedDeriv_succ]

lemma evalPos_eulerDerivCLM (f : ExpSchwartzPosReal) {t : ℝ} (ht : 0 < t) :
    (eulerDerivCLM f).evalPos t = eulerDerivC f.evalPos t := by
  rw [evalPos_of_pos _ ht, logFun_eulerDerivCLM,
    show deriv f.logFun (Real.log t) = iteratedDeriv 1 f.logFun (Real.log t) by
      rw [iteratedDeriv_one],
    ← f.iterate_eulerDerivC_evalPos 1 ht, Function.iterate_one]

/-- Additive shift in logarithmic coordinates, `(logShiftCLM s f).logFun x = f.logFun (x + s)`.
For `s = Real.log a` with `a > 0`, this is multiplicative dilation `t ↦ f(a * t)`. -/
def logShiftCLM (s : ℝ) : ExpSchwartzPosReal →L[ℂ] ExpSchwartzPosReal :=
  let L : ExpSchwartzPosReal →ₗ[ℂ] ExpSchwartzPosReal :=
    { toFun := fun f ↦
        { logFun := fun x ↦ f.logFun (x + s)
          smooth' := f.smooth'.comp (contDiff_id.add contDiff_const)
          decay' := fun N k ↦
            ⟨expWeight N (-s) * seminorm N k f, fun x ↦ by
              rw [iteratedDeriv_comp_add_const]
              have hw : expWeight N x ≤ expWeight N (x + s) * expWeight N (-s) := by
                simpa using expWeight_add_le N (x + s) (-s)
              calc expWeight N x * ‖iteratedDeriv k f.logFun (x + s)‖
                  ≤ (expWeight N (x + s) * expWeight N (-s)) *
                      ‖iteratedDeriv k f.logFun (x + s)‖ := by gcongr
                _ = expWeight N (-s) * (expWeight N (x + s) *
                      ‖iteratedDeriv k f.logFun (x + s)‖) := by ring
                _ ≤ expWeight N (-s) * seminorm N k f :=
                    mul_le_mul_of_nonneg_left (le_seminorm N k f (x + s))
                      (expWeight_pos N (-s)).le⟩ }
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms L fun ⟨N, k⟩ ↦
      ⟨{(N, k)}, ⟨expWeight N (-s), (expWeight_pos N (-s)).le⟩, fun f ↦ by
        simp only [Finset.sup_singleton, seminormFamily]
        refine seminorm_le_bound N k (L f)
          (mul_nonneg (expWeight_pos N (-s)).le (apply_nonneg _ _)) fun x ↦ ?_
        change expWeight N x * ‖iteratedDeriv k (fun y ↦ f.logFun (y + s)) x‖ ≤
          expWeight N (-s) * seminorm N k f
        rw [iteratedDeriv_comp_add_const]
        have hw : expWeight N x ≤ expWeight N (x + s) * expWeight N (-s) := by
          simpa using expWeight_add_le N (x + s) (-s)
        calc expWeight N x * ‖iteratedDeriv k f.logFun (x + s)‖
            ≤ (expWeight N (x + s) * expWeight N (-s)) *
                ‖iteratedDeriv k f.logFun (x + s)‖ := by gcongr
          _ = expWeight N (-s) * (expWeight N (x + s) *
                ‖iteratedDeriv k f.logFun (x + s)‖) := by ring
          _ ≤ expWeight N (-s) * seminorm N k f :=
              mul_le_mul_of_nonneg_left (le_seminorm N k f (x + s))
                (expWeight_pos N (-s)).le⟩ }

@[simp, grind =]
lemma logFun_logShiftCLM (s : ℝ) (f : ExpSchwartzPosReal) (x : ℝ) :
    (logShiftCLM s f).logFun x = f.logFun (x + s) := rfl

lemma evalPos_logShiftCLM_log {a : ℝ} (ha : 0 < a) (f : ExpSchwartzPosReal) {t : ℝ} (ht : 0 < t) :
    (logShiftCLM (Real.log a) f).evalPos t = f.evalPos (a * t) := by
  rw [evalPos_of_pos _ ht, logFun_logShiftCLM, evalPos_of_pos _ (mul_pos ha ht),
    Real.log_mul ha.ne' ht.ne', add_comm]

private lemma support_iteratedDeriv_subset_tsupport (F : ℝ → ℂ) (k : ℕ) :
    Function.support (iteratedDeriv k F) ⊆ tsupport F := by
  induction k with
  | zero =>
    simpa [iteratedDeriv_zero] using subset_tsupport F
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ] at hx
    have h1 : x ∈ tsupport (iteratedDeriv k F) := support_deriv_subset hx
    have h2 : tsupport (iteratedDeriv k F) ⊆ tsupport F :=
      closure_minimal ih (isClosed_tsupport F)
    exact h2 h1

/-- Any smooth compactly supported function `F : ℝ → ℂ` defines an element of
`ExpSchwartzPosReal`. -/
def ofCompactSupport (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupp : HasCompactSupport F) :
    ExpSchwartzPosReal where
  logFun := F
  smooth' := hF
  decay' := fun N k ↦ by
    have hcont : Continuous (fun x ↦ expWeight N x * ‖iteratedDeriv k F x‖) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        ((hF.of_le (mod_cast le_top)).continuous_iteratedDeriv k le_rfl).norm
    have hcs : HasCompactSupport (fun x ↦ expWeight N x * ‖iteratedDeriv k F x‖) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ ?_
      rw [Function.mem_support] at hx
      have hne : iteratedDeriv k F x ≠ 0 := by
        intro h0
        apply hx
        simp [h0]
      exact support_iteratedDeriv_subset_tsupport F k hne
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
    exact ⟨C, fun x ↦ by
      have hx := hC x
      rwa [Real.norm_of_nonneg (mul_nonneg (expWeight_pos N x).le (norm_nonneg _))] at hx⟩

@[simp, grind =]
lemma logFun_ofCompactSupport (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hsupp : HasCompactSupport F) :
    (ofCompactSupport F hF hsupp).logFun = F := rfl

end ExpSchwartzPosReal

end ExpSchwartzDef

end PeriodicSchauder
