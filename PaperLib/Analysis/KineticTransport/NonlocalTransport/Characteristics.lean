/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.NonautonomousFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Backward Characteristic Flow and Joint Regularity for Nonlocal 1D Transport

Backward characteristic trajectories, forward-backward flow inversion, spatial $C^1$ regularity,
the backward characteristic transport equation, and joint $C^1$ regularity on
$[0, T] \times P \times \mathbb{R}$ for parameter-preserving one-dimensional transport
$\partial_t f(t, \eta, r) + \partial_r(V(t, \eta, r)\, f(t, \eta, r)) = 0$.

## Main declarations

* `KineticTransport.backwardChar`, `KineticTransport.backwardChar_def`,
  `KineticTransport.backwardChar_apply`, and `KineticTransport.backwardChar_zero`: backward
  characteristic map
  $r_0(t, \eta, r) = \mathrm{nonautFlow}(s \mapsto V(s, \eta, \cdot), 0, T, t, r, 0)$ and its
  initial-time evaluation at $t = 0$.
* `KineticTransport.nonautFlow_zero_backwardChar`, `KineticTransport.backwardChar_nonautFlow_zero`,
  and `KineticTransport.bijective_backwardChar`: forward-backward flow inversion identities and
  spatial bijectivity on $\mathbb{R}$ for every $(t, \eta) \in [0, T] \times P$.
* `KineticTransport.contDiff_nonautFlow_frozen` and `KineticTransport.contDiff_backwardChar_r`:
  spatial $C^1$ regularity of the frozen-parameter flow and $r \mapsto r_0(t, \eta, r)$.
* `KineticTransport.hasDerivWithinAt_backwardChar_time`: characteristic transport equation
  $\partial_t\big|_{[0, T]} r_0(t, \eta, r) + V(t, \eta, r)\, \partial_r r_0(t, \eta, r) = 0$.
* `KineticTransport.contDiffOn_backwardChar`: joint $C^1$ regularity of $(t, \eta, r) \mapsto
  r_0(t, \eta, r)$ on $[0, T] \times P \times \mathbb{R}$ via the Banach-space implicit function
  theorem.
-/

@[expose] public section

namespace KineticTransport

open Filter Function intervalIntegral Metric Set Topology
open scoped ContDiff

/-! ### 1. Backward characteristic map -/

section BackwardCharacteristicDef

variable {P : Type*}

/-- Backward characteristic map $r_0(t, \eta, r)$ associated with a scalar velocity field
$V(s, \eta, y)$ on $[0, T]$, obtained by solving $\dot{y}(s) = V(s, \eta, y(s))$ backward from
$y(t) = r$ to time $s = 0$:
\[
  r_0(t, \eta, r) \coloneqq \mathrm{nonautFlow}\bigl(s \mapsto V(s, \eta, \cdot),\, 0,\, T,\, t,\,
  r,\, 0\bigr).
\] -/
noncomputable def backwardChar (V : ℝ → P → ℝ → ℝ) (T t : ℝ) (η : P) (r : ℝ) : ℝ :=
  ODE.nonautFlow (fun s y ↦ V s η y) 0 T t r 0

/-- Definitional expansion of `KineticTransport.backwardChar`. -/
theorem backwardChar_def (V : ℝ → P → ℝ → ℝ) (T : ℝ) :
    backwardChar V T = fun t η r ↦ ODE.nonautFlow (fun s y ↦ V s η y) 0 T t r 0 := rfl

/-- Evaluation of `KineticTransport.backwardChar` as a nonautonomous ODE flow. -/
theorem backwardChar_apply (V : ℝ → P → ℝ → ℝ) (T t : ℝ) (η : P) (r : ℝ) :
    backwardChar V T t η r = ODE.nonautFlow (fun s y ↦ V s η y) 0 T t r 0 := rfl

@[simp, grind =]
theorem backwardChar_zero (V : ℝ → P → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (η : P) (r : ℝ) :
    backwardChar V T 0 η r = r :=
  ODE.nonautFlow_init (fun s y ↦ V s η y) ⟨le_rfl, hT⟩ r

end BackwardCharacteristicDef

/-! ### 2. Flow inversion, spatial regularity, and backward transport equation -/

section FrozenFlowSlice

variable {P : Type*}

private lemma hasDerivAt_of_contDiff1_real {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    HasDerivAt g (deriv g x) x :=
  (hg.differentiable one_ne_zero x).hasDerivAt

private lemma fderiv_eq_smulRight_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    fderiv ℝ g x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g x) :=
  (hasDerivAt_of_contDiff1_real hg x).hasFDerivAt.fderiv

private lemma abs_sub_le_of_mem_uIcc {s t u : ℝ} (hs : s ∈ uIcc t u) : |s - t| ≤ |u - t| := by
  rw [mem_uIcc] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact by rw [abs_le]; constructor <;> linarith [le_abs_self (u - t), neg_le_abs (u - t)]

private lemma iter_le1_continuousOn_banach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {s : Set ℝ}
    (hF_cont : ContinuousOn (uncurry F) (s ×ˢ univ))
    (hF_fd : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (F p.1) p.2) (s ×ˢ univ)) :
    ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (F p.1) p.2) (s ×ˢ univ) := by
  intro k hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hk) with rfl | rfl
  · have hfun : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (F p.1) p.2) =
        (continuousMultilinearCurryFin0 ℝ E E).symm ∘ (uncurry F) := by
      ext p; simp [iteratedFDeriv_zero_eq_comp, uncurry]
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp_continuousOn hF_cont
  · have hfun : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 1 (F p.1) p.2) =
        (continuousMultilinearCurryFin1 ℝ E E).symm ∘ (fun p : ℝ × E ↦ fderiv ℝ (F p.1) p.2) := by
      ext p; simp
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ E E).symm.continuous.comp_continuousOn hF_fd

private lemma iter_le1_continuousOn {F : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hF_cont : ContinuousOn (uncurry F) (s ×ˢ univ))
    (hF_smooth : ∀ τ ∈ s, ContDiff ℝ 1 (F τ))
    (hF_deriv : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (F p.1) p.2) (s ×ˢ univ)) :
    ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ k (F p.1) p.2) (s ×ˢ univ) := by
  refine iter_le1_continuousOn_banach hF_cont ?_
  have hlin : Continuous (fun c : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous
  exact (hlin.comp_continuousOn hF_deriv).congr fun p hp ↦
    fderiv_eq_smulRight_deriv (hF_smooth p.1 hp.1) p.2

/-- **Forward-from-backward flow inversion**: flowing forward from $(0, r_0(t, \eta, r))$ to time
$t \in [0, T]$ recovers $r$ (`\label{thm:nt-char-flow}`(i)). -/
theorem nonautFlow_zero_backwardChar {V : ℝ → P → ℝ → ℝ} {T L_V t : ℝ} {η : P}
    (ht : t ∈ Icc 0 T) (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 η p.2) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ r₁ r₂ : ℝ, |V τ η r₁ - V τ η r₂| ≤ L_V * |r₁ - r₂|) (r : ℝ) :
    ODE.nonautFlow (fun s y ↦ V s η y) 0 T 0 (backwardChar V T t η r) t = r :=
  ODE.nonautFlow_inv ht ⟨le_rfl, ht.1.trans ht.2⟩ hV_cont
    (fun τ hτ x y ↦ by simpa only [Real.norm_eq_abs] using hV_lip τ hτ x y) r

/-- **Backward-from-forward flow inversion**: flowing forward from $(0, y)$ to time $t \in [0, T]$
and then applying $r_0(t, \eta, \cdot)$ recovers $y$ (`\label{thm:nt-char-flow}`(i)). -/
theorem backwardChar_nonautFlow_zero {V : ℝ → P → ℝ → ℝ} {T L_V t : ℝ} {η : P}
    (ht : t ∈ Icc 0 T) (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 η p.2) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ r₁ r₂ : ℝ, |V τ η r₁ - V τ η r₂| ≤ L_V * |r₁ - r₂|) (y : ℝ) :
    backwardChar V T t η (ODE.nonautFlow (fun s z ↦ V s η z) 0 T 0 y t) = y :=
  ODE.nonautFlow_inv ⟨le_rfl, ht.1.trans ht.2⟩ ht hV_cont
    (fun τ hτ x z ↦ by simpa only [Real.norm_eq_abs] using hV_lip τ hτ x z) y

/-- For every $t \in [0, T]$ and $\eta \in P$, $r \mapsto r_0(t, \eta, r)$ is bijective on
$\mathbb{R}$ (`\label{thm:nt-char-flow}`(i)). -/
theorem bijective_backwardChar {V : ℝ → P → ℝ → ℝ} {T L_V t : ℝ} {η : P}
    (ht : t ∈ Icc 0 T) (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 η p.2) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ r₁ r₂ : ℝ, |V τ η r₁ - V τ η r₂| ≤ L_V * |r₁ - r₂|) :
    Function.Bijective (fun r : ℝ ↦ backwardChar V T t η r) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun y ↦ ODE.nonautFlow (fun s z ↦ V s η z) 0 T 0 y t,
      fun r ↦ nonautFlow_zero_backwardChar ht hV_cont hV_lip r,
      fun y ↦ backwardChar_nonautFlow_zero ht hV_cont hV_lip y⟩

/-- **Spatial $C^1$ regularity of the frozen-velocity flow**: for fixed $t_0, s \in [0, T]$ and
$\eta \in P$, $r \mapsto \mathrm{nonautFlow}(\tau \mapsto V(\tau, \eta, \cdot), 0, T, t_0, r, s)$ is
$C^1$ on $\mathbb{R}$. -/
theorem contDiff_nonautFlow_frozen {V : ℝ → P → ℝ → ℝ} {T L_V t₀ s : ℝ} {η : P}
    (ht₀ : t₀ ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 η p.2) (Icc 0 T ×ˢ univ))
    (hV_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (V τ η))
    (hV_deriv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.1 η) p.2) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ r₁ r₂ : ℝ, |V τ η r₁ - V τ η r₂| ≤ L_V * |r₁ - r₂|) :
    ContDiff ℝ 1 (fun r : ℝ ↦ ODE.nonautFlow (fun τ y ↦ V τ η y) 0 T t₀ r s) := by
  have hV_unc : ContinuousOn (uncurry fun τ y ↦ V τ η y) (Icc 0 T ×ˢ univ) := hV_cont
  simpa using ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ht₀ hs
    (fun τ hτ ↦ by simpa using hV_smooth τ hτ)
    (iter_le1_continuousOn hV_unc hV_smooth hV_deriv_cont)
    (fun τ hτ x y ↦ by simpa only [Real.norm_eq_abs] using hV_lip τ hτ x y)

/-- Spatial $C^1$ regularity of $r \mapsto r_0(t, \eta, r)$ on $\mathbb{R}$. -/
theorem contDiff_backwardChar_r {V : ℝ → P → ℝ → ℝ} {T L_V t : ℝ} {η : P}
    (ht : t ∈ Icc 0 T)
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 η p.2) (Icc 0 T ×ˢ univ))
    (hV_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (V τ η))
    (hV_deriv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.1 η) p.2) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ r₁ r₂ : ℝ, |V τ η r₁ - V τ η r₂| ≤ L_V * |r₁ - r₂|) :
    ContDiff ℝ 1 (fun r : ℝ ↦ backwardChar V T t η r) :=
  contDiff_nonautFlow_frozen ht ⟨le_rfl, ht.1.trans ht.2⟩ hV_cont hV_smooth hV_deriv_cont hV_lip

/-- **Transport equation for the backward characteristic** (`\label{thm:nt-char-flow}`(ii)):
for every $(t, \eta, r) \in [0, T] \times P \times \mathbb{R}$,
\[
  \partial_t\big|_{[0, T]} r_0(t, \eta, r) + V(t, \eta, r)\, \partial_r r_0(t, \eta, r) = 0.
\] -/
theorem hasDerivWithinAt_backwardChar_time {V : ℝ → P → ℝ → ℝ} {T L_V t : ℝ} {η : P}
    (ht : t ∈ Icc 0 T)
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 η p.2) (Icc 0 T ×ˢ univ))
    (hV_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (V τ η))
    (hV_deriv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.1 η) p.2) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ r₁ r₂ : ℝ, |V τ η r₁ - V τ η r₂| ≤ L_V * |r₁ - r₂|) (r : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ backwardChar V T u η r)
      (-(V t η r * deriv (fun y : ℝ ↦ backwardChar V T t η y) r)) (Icc 0 T) t := by
  have hcd := contDiff_backwardChar_r ht hV_cont hV_smooth hV_deriv_cont hV_lip
  have hinit := ODE.hasDerivWithinAt_nonautFlow_initTime (F := fun s y ↦ V s η y)
    ht ⟨le_rfl, ht.1.trans ht.2⟩ hV_cont
    (fun τ hτ x y ↦ by simpa only [Real.norm_eq_abs] using hV_lip τ hτ x y)
    (hcd.differentiable one_ne_zero r)
  have hfd : fderiv ℝ (fun y : ℝ ↦ backwardChar V T t η y) r (-V t η r) =
      -(V t η r * deriv (fun y : ℝ ↦ backwardChar V T t η y) r) := by
    rw [fderiv_eq_smulRight_deriv hcd r, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul]; ring
  simpa only [backwardChar_apply] using hinit.congr_deriv hfd

end FrozenFlowSlice

/-! ### 3. Joint $C^1$ regularity via the implicit function theorem -/

section JointRegularity

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Joint $C^1$ regularity of the backward characteristic** (`\label{thm:nt-char-joint-c1}`):
when $V(t, \eta, r)$ is continuous on $[0, T] \times P \times \mathbb{R}$, $C^1$ in $(\eta, r)$
with jointly continuous spatial Fréchet derivative and compact spatial support, the backward
characteristic map $(t, \eta, r) \mapsto r_0(t, \eta, r)$ is $C^1$ on $[0, T] \times P \times
\mathbb{R}$. -/
theorem contDiffOn_backwardChar [ProperSpace P] {V : ℝ → P → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T)
    (hV_cont : ContinuousOn (fun q : ℝ × P × ℝ ↦ V q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ))
    (hV_smooth : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (Function.uncurry (V t)))
    (hV_fderiv_cont : ContinuousOn
      (fun q : ℝ × P × ℝ ↦ fderiv ℝ (Function.uncurry (V q.1)) (q.2.1, q.2.2))
      (Icc 0 T ×ˢ univ))
    (hV_supp : ∃ S_V : Set (P × ℝ), IsCompact S_V ∧
      ∀ t ∈ Icc 0 T, ∀ η r, (η, r) ∉ S_V → V t η r = 0) :
    ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ backwardChar V T q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨S_V, hSV_comp, hSV_zero⟩ := hV_supp
  let Vext : ℝ → P → ℝ → ℝ := fun t η r ↦ V (projIcc 0 T hT.le t) η r
  have hVext_eq {t : ℝ} (ht : t ∈ Icc 0 T) (η : P) (r : ℝ) : Vext t η r = V t η r := by
    simp [Vext, projIcc_of_mem hT.le ht]
  have hVext_cont : Continuous (fun q : ℝ × P × ℝ ↦ Vext q.1 q.2.1 q.2.2) :=
    hV_cont.comp_continuous
      ((continuous_subtype_val.comp ((continuous_projIcc (h := hT.le)).comp continuous_fst)).prodMk
        continuous_snd)
      fun q ↦ ⟨(projIcc 0 T hT.le q.1).2, mem_univ _⟩
  have hVext_smooth (t : ℝ) : ContDiff ℝ 1 (Function.uncurry (Vext t)) :=
    hV_smooth _ (projIcc 0 T hT.le t).2
  have hVext_fd_cont : Continuous
      (fun q : ℝ × P × ℝ ↦ fderiv ℝ (Function.uncurry (Vext q.1)) (q.2.1, q.2.2)) :=
    hV_fderiv_cont.comp_continuous
      ((continuous_subtype_val.comp ((continuous_projIcc (h := hT.le)).comp continuous_fst)).prodMk
        continuous_snd)
      fun q ↦ ⟨(projIcc 0 T hT.le q.1).2, mem_univ _⟩
  have hVext_fd_zero (t : ℝ) {p : P × ℝ} (hnot : p ∉ S_V) :
      fderiv ℝ (Function.uncurry (Vext t)) p = 0 := by
    have hev : Function.uncurry (Vext t) =ᶠ[𝓝 p] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hSV_comp.isClosed.isOpen_compl.mem_nhds hnot) fun z hz ↦
        hSV_zero _ (projIcc 0 T hT.le t).2 z.1 z.2 hz
    exact ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hev).fderiv
  let a : ℝ := -1
  let b : ℝ := T + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hsub_ab : Icc 0 T ⊆ Ioo a b := fun t ht ↦
    ⟨by dsimp [a]; linarith [ht.1], by dsimp [b]; linarith [ht.2]⟩
  obtain ⟨C_V, hCV⟩ := (isCompact_Icc.prod hSV_comp).exists_bound_of_continuousOn
    (hVext_fd_cont.norm.continuousOn (s := Icc a b ×ˢ S_V))
  have hCV' {t : ℝ} {p : P × ℝ} (ht : t ∈ Icc a b) (hp : p ∈ S_V) :
      ‖fderiv ℝ (Function.uncurry (Vext t)) p‖ ≤ C_V := by
    simpa only [norm_norm] using hCV (t, p) ⟨ht, hp⟩
  let L_V : ℝ := max C_V 0
  have hVext_fd_bound (t : ℝ) (p : P × ℝ) : ‖fderiv ℝ (Function.uncurry (Vext t)) p‖ ≤ L_V := by
    by_cases hp : p ∈ S_V
    · by_cases ht : t ∈ Icc a b
      · exact (hCV' ht hp).trans (le_max_left _ _)
      · have hmem_ab : (projIcc 0 T hT.le t : ℝ) ∈ Icc a b :=
          Ioo_subset_Icc_self (hsub_ab (projIcc 0 T hT.le t).2)
        have heq_fn : Vext t = Vext (projIcc 0 T hT.le t) := by
          ext η r; simp [Vext, projIcc_of_mem hT.le (projIcc 0 T hT.le t).2]
        rw [heq_fn]
        exact (hCV' hmem_ab hp).trans (le_max_left _ _)
    · rw [hVext_fd_zero t hp, norm_zero]; exact le_max_right _ _
  have hVext_lip (t : ℝ) (η : P) (r₁ r₂ : ℝ) : |Vext t η r₁ - Vext t η r₂| ≤ L_V * |r₁ - r₂| := by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ (hVext_smooth t).differentiable one_ne_zero p)
      (fun p _ ↦ hVext_fd_bound t p) (mem_univ (η, r₂)) (mem_univ (η, r₁))
    simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs, Prod.norm_def, Prod.fst_sub,
      Prod.snd_sub, sub_self, norm_zero, max_eq_right (abs_nonneg (r₁ - r₂))] using hmvt
  let Vlift : ℝ → (P × ℝ) → (P × ℝ) := fun t p ↦ (0, Vext t p.1 p.2)
  have hVlift_cont : Continuous (uncurry Vlift) := continuous_const.prodMk hVext_cont
  have hVlift_smooth (t : ℝ) : ContDiff ℝ 1 (Vlift t) := contDiff_const.prodMk (hVext_smooth t)
  have hVlift_fderiv (t : ℝ) (p : P × ℝ) :
      fderiv ℝ (Vlift t) p =
        (ContinuousLinearMap.inr ℝ P ℝ).comp (fderiv ℝ (Function.uncurry (Vext t)) p) :=
    ((hasFDerivAt_const (0 : P) p).prodMk
      ((hVext_smooth t).differentiable one_ne_zero p).hasFDerivAt).fderiv
  have hVlift_fd_cont : Continuous (fun q : ℝ × (P × ℝ) ↦ fderiv ℝ (Vlift q.1) q.2) := by
    simp_rw [hVlift_fderiv]
    exact ((ContinuousLinearMap.compL ℝ (P × ℝ) ℝ (P × ℝ))
      (ContinuousLinearMap.inr ℝ P ℝ)).continuous.comp hVext_fd_cont
  have hVlift_lip (t : ℝ) (p₁ p₂ : P × ℝ) : ‖Vlift t p₁ - Vlift t p₂‖ ≤ L_V * ‖p₁ - p₂‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ (hVlift_smooth t).differentiable one_ne_zero p)
      (fun p _ ↦ by
        rw [hVlift_fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun v ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, Prod.norm_mk,
          norm_zero, max_eq_right (norm_nonneg _)]
        exact ((fderiv ℝ (Function.uncurry (Vext t)) p).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hVext_fd_bound t p) (norm_nonneg v)))
      (mem_univ p₂) (mem_univ p₁)
  have hV_c_ab (η : P) : ContinuousOn (uncurry (fun τ y ↦ Vext τ η y)) (Icc a b ×ˢ univ) :=
    (hVext_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).continuousOn
  have hV_l_ab (η : P) : ∀ τ ∈ Icc a b, ∀ x y : ℝ, ‖Vext τ η x - Vext τ η y‖ ≤ L_V * ‖x - y‖ :=
    fun τ _ x y ↦ by simpa only [Real.norm_eq_abs] using hVext_lip τ η x y
  have hflow_lift {t₀ s : ℝ} (ht₀ : t₀ ∈ Icc a b) (hs : s ∈ Icc a b) (η : P) (r : ℝ) :
      ODE.nonautFlow Vlift a b t₀ (η, r) s =
        (η, ODE.nonautFlow (fun τ y ↦ Vext τ η y) a b t₀ r s) :=
    (ODE.eq_nonautFlow_of_hasDerivAt ht₀ hVlift_cont.continuousOn (fun τ _ ↦ hVlift_lip τ)
      (continuousOn_const.prodMk (ODE.continuousOn_nonautFlow ht₀ (hV_c_ab η) (hV_l_ab η) r))
      (by simp [ODE.nonautFlow_init _ ht₀ r])
      (fun τ hτ ↦ (hasDerivAt_const τ η).prodMk
        (ODE.hasDerivAt_nonautFlow ht₀ (hV_c_ab η) (hV_l_ab η) r hτ)) hs).symm
  have hflow_agree {t₀ s : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (η : P) (r : ℝ) :
      ODE.nonautFlow (fun τ y ↦ Vext τ η y) a b t₀ r s =
        ODE.nonautFlow (fun τ y ↦ V τ η y) 0 T t₀ r s := by
    have hV0_c : ContinuousOn (uncurry (fun τ y ↦ V τ η y)) (Icc 0 T ×ˢ univ) :=
      hV_cont.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have hV0_l : ∀ τ ∈ Icc 0 T, ∀ x y : ℝ, ‖V τ η x - V τ η y‖ ≤ L_V * ‖x - y‖ :=
      fun τ hτ x y ↦ by simpa only [Real.norm_eq_abs, hVext_eq hτ] using hVext_lip τ η x y
    have hsub : Icc 0 T ⊆ Icc a b :=
      Icc_subset_Icc (by dsimp [a]; linarith) (by dsimp [b]; linarith)
    exact ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀ hV0_c hV0_l
      ((ODE.continuousOn_nonautFlow (hsub ht₀) (hV_c_ab η) (hV_l_ab η) r).mono hsub)
      (ODE.nonautFlow_init _ (hsub ht₀) r)
      (fun τ hτ ↦ by
        have hd :=
          (ODE.hasDerivWithinAt_nonautFlow (hsub ht₀) (hV_c_ab η) (hV_l_ab η) r (hsub hτ)).mono hsub
        simpa only [hVext_eq hτ] using hd) hs
  have hiter_lift : ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun q : ℝ × (P × ℝ) ↦ iteratedFDeriv ℝ k (Vlift q.1) q.2)
        (Icc a b ×ˢ univ) :=
    iter_le1_continuousOn_banach hVlift_cont.continuousOn hVlift_fd_cont.continuousOn
  let Φ₀ : (P × ℝ) → C(Icc a b, P × ℝ) := fun p ↦
    ⟨fun s : Icc a b ↦ ODE.nonautFlow Vlift a b 0 p s,
      (ODE.continuousOn_nonautFlow h0_ab hVlift_cont.continuousOn (fun τ _ ↦ hVlift_lip τ)
        p).comp_continuous continuous_subtype_val fun s ↦ s.2⟩
  have hΦ₀_cd1 : ContDiff ℝ 1 Φ₀ := by
    simpa using ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) h0_ab hVlift_cont.continuousOn
      (fun τ _ ↦ by simpa using hVlift_smooth τ) hiter_lift (fun τ _ ↦ hVlift_lip τ)
  let W : Set ((ℝ × P × ℝ) × ℝ) := (Ioo a b ×ˢ (univ ×ˢ univ)) ×ˢ univ
  have hW_open : IsOpen W := (isOpen_Ioo.prod (isOpen_univ.prod isOpen_univ)).prod isOpen_univ
  let G : (ℝ × P × ℝ) × ℝ → ℝ := fun z ↦
    ODE.nonautFlow (fun τ y ↦ Vext τ z.1.2.1 y) a b 0 z.2 z.1.1 - z.1.2.2
  have hX_cont : ContinuousOn
      (fun z : (ℝ × P × ℝ) × ℝ ↦
        ODE.nonautFlow (fun τ y ↦ Vext τ z.1.2.1 y) a b 0 z.2 z.1.1) W := by
    have hev : Continuous (fun q : C(Icc a b, P × ℝ) × Icc a b ↦ (q.1 q.2).2) :=
      continuous_snd.comp continuous_eval
    exact (hev.comp ((hΦ₀_cd1.continuous.comp
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)).prodMk
      ((continuous_projIcc (h := hab)).comp
        (continuous_fst.comp continuous_fst)))).continuousOn.congr fun z hz ↦ by
          have hz_mem := Ioo_subset_Icc_self hz.1.1
          simp [Φ₀, projIcc_of_mem hab hz_mem, hflow_lift h0_ab hz_mem]
  let P_in : ((ℝ × P × ℝ) × ℝ) →L[ℝ] (P × ℝ) :=
    ((ContinuousLinearMap.fst ℝ P ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (P × ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × P × ℝ) ℝ))).prod
      (ContinuousLinearMap.snd ℝ (ℝ × P × ℝ) ℝ)
  let P_t : ((ℝ × P × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (P × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × P × ℝ) ℝ)
  let P_r : ((ℝ × P × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ P ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (P × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × P × ℝ) ℝ))
  let dG : (ℝ × P × ℝ) × ℝ → (((ℝ × P × ℝ) × ℝ) →L[ℝ] ℝ) := fun z ↦
    if ht : z.1.1 ∈ Icc a b then
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (Vext z.1.1 z.1.2.1 (ODE.nonautFlow (fun τ y ↦ Vext τ z.1.2.1 y) a b 0 z.2 z.1.1))).comp
        P_t +
      (((ContinuousLinearMap.snd ℝ P ℝ).comp
          ((ContinuousMap.evalCLM (R := ℝ) (⟨z.1.1, ht⟩ : Icc a b)).comp
            (fderiv ℝ Φ₀ (z.1.2.1, z.2)))).comp P_in) - P_r
    else 0
  have hdG_cont : ContinuousOn dG W := by
    have hV_z : ContinuousOn
        (fun z : (ℝ × P × ℝ) × ℝ ↦
          Vext z.1.1 z.1.2.1 (ODE.nonautFlow (fun τ y ↦ Vext τ z.1.2.1 y) a b 0 z.2 z.1.1)) W :=
      hVext_cont.comp_continuousOn
        (((continuous_fst.comp continuous_fst).continuousOn :
            ContinuousOn (fun z : (ℝ × P × ℝ) × ℝ ↦ z.1.1) W).prodMk
          (((continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousOn :
              ContinuousOn (fun z : (ℝ × P × ℝ) × ℝ ↦ z.1.2.1) W).prodMk hX_cont))
    have hterm1 : ContinuousOn
        (fun z : (ℝ × P × ℝ) × ℝ ↦
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (Vext z.1.1 z.1.2.1
              (ODE.nonautFlow (fun τ y ↦ Vext τ z.1.2.1 y) a b 0 z.2 z.1.1))).comp P_t) W :=
      (((ContinuousLinearMap.compL ℝ ((ℝ × P × ℝ) × ℝ) ℝ ℝ).flip P_t).continuous.comp
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous).comp_continuousOn hV_z
    have hterm2 : ContinuousOn
        (fun z : (ℝ × P × ℝ) × ℝ ↦
          if ht : z.1.1 ∈ Icc a b then
            (((ContinuousLinearMap.snd ℝ P ℝ).comp
                ((ContinuousMap.evalCLM (R := ℝ) (⟨z.1.1, ht⟩ : Icc a b)).comp
                  (fderiv ℝ Φ₀ (z.1.2.1, z.2)))).comp P_in)
          else 0) W := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
      rw [Metric.continuousAt_iff]; intro ε hε
      have hfd_cont : Continuous (fun p : P × ℝ ↦ fderiv ℝ Φ₀ p) :=
        hΦ₀_cd1.continuous_fderiv one_ne_zero
      let p₀ : P × ℝ := (z₀.1.1.2.1, z₀.1.2)
      let C_in : ℝ := ‖P_in‖ + 1
      obtain ⟨δ₁, hδ₁, hfd_near⟩ := Metric.continuousAt_iff.mp
        (hfd_cont.continuousAt (x := p₀)) (ε / (2 * C_in)) (div_pos hε (by positivity))
      let B_unit : Set (P × ℝ) := closedBall 0 1
      let evalL : (P × ℝ) × Icc a b → ℝ := fun q ↦ (fderiv ℝ Φ₀ p₀ q.1 q.2).2
      have hevalL_cont : Continuous evalL :=
        continuous_snd.comp (continuous_eval.comp
          (((fderiv ℝ Φ₀ p₀).continuous.comp continuous_fst).prodMk continuous_snd))
      obtain ⟨δ₂, hδ₂, hevalL_unif⟩ := Metric.uniformContinuousOn_iff.mp
        (((isCompact_closedBall (0 : P × ℝ) 1).prod
            isCompact_univ).uniformContinuousOn_of_continuous
          hevalL_cont.continuousOn) (ε / (2 * C_in)) (div_pos hε (by positivity))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
      have hz_t : z.1.1.1 ∈ Icc a b := Ioo_subset_Icc_self z.2.1.1
      have hz₀_t : z₀.1.1.1 ∈ Icc a b := Ioo_subset_Icc_self z₀.2.1.1
      have hz_p : dist (z.1.1.2.1, z.1.2) p₀ < δ₁ := by
        have h1 : dist z.1 z₀.1 < min δ₁ δ₂ := hz
        rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq] at h1
        rw [Prod.dist_eq]
        exact max_lt ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt
          ((le_max_left _ _).trans_lt (h1.trans_le (min_le_left _ _)))))
          ((le_max_right _ _).trans_lt (h1.trans_le (min_le_left _ _)))
      have hz_time : dist (⟨z.1.1.1, hz_t⟩ : Icc a b) ⟨z₀.1.1.1, hz₀_t⟩ < δ₂ := by
        have h1 : dist z.1 z₀.1 < min δ₁ δ₂ := hz
        rw [Prod.dist_eq, Prod.dist_eq] at h1
        exact (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt
          (h1.trans_le (min_le_right _ _)))
      rw [dist_eq_norm]
      change ‖(if ht : z.1.1.1 ∈ Icc a b then
          (((ContinuousLinearMap.snd ℝ P ℝ).comp
              ((ContinuousMap.evalCLM (R := ℝ) (⟨z.1.1.1, ht⟩ : Icc a b)).comp
                (fderiv ℝ Φ₀ (z.1.1.2.1, z.1.2)))).comp P_in)
        else 0) -
        (if ht : z₀.1.1.1 ∈ Icc a b then
          (((ContinuousLinearMap.snd ℝ P ℝ).comp
              ((ContinuousMap.evalCLM (R := ℝ) (⟨z₀.1.1.1, ht⟩ : Icc a b)).comp
                (fderiv ℝ Φ₀ p₀))).comp P_in)
        else 0)‖ < ε
      rw [dite_eq_left hz_t, dite_eq_left hz₀_t]
      let L_z := (ContinuousLinearMap.snd ℝ P ℝ).comp
        ((ContinuousMap.evalCLM (R := ℝ) (⟨z.1.1.1, hz_t⟩ : Icc a b)).comp
          (fderiv ℝ Φ₀ (z.1.1.2.1, z.1.2)))
      let L_mid := (ContinuousLinearMap.snd ℝ P ℝ).comp
        ((ContinuousMap.evalCLM (R := ℝ) (⟨z.1.1.1, hz_t⟩ : Icc a b)).comp
          (fderiv ℝ Φ₀ p₀))
      let L_0 := (ContinuousLinearMap.snd ℝ P ℝ).comp
        ((ContinuousMap.evalCLM (R := ℝ) (⟨z₀.1.1.1, hz₀_t⟩ : Icc a b)).comp
          (fderiv ℝ Φ₀ p₀))
      have h1_norm : ‖L_z - L_mid‖ ≤ ε / (2 * C_in) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        have hdiff_v : (L_z - L_mid) v =
            ((fderiv ℝ Φ₀ (z.1.1.2.1, z.1.2) - fderiv ℝ Φ₀ p₀) v ⟨z.1.1.1, hz_t⟩).2 := rfl
        rw [hdiff_v, Real.norm_eq_abs]
        have hfd_lt := hfd_near hz_p; rw [dist_eq_norm] at hfd_lt
        exact (le_max_right _ _).trans ((ContinuousMap.norm_coe_le_norm _ _).trans
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hfd_lt.le (norm_nonneg v))))
      have h2_norm : ‖L_mid - L_0‖ ≤ ε / (2 * C_in) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        by_cases hv : v = 0
        · simp [hv]
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let u : P × ℝ := ‖v‖⁻¹ • v
          have hu_mem : u ∈ B_unit := by simp [B_unit, u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
          have hpair : dist (u, (⟨z.1.1.1, hz_t⟩ : Icc a b)) (u, ⟨z₀.1.1.1, hz₀_t⟩) < δ₂ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hz_time
          have hev_u := (hevalL_unif (u, ⟨z.1.1.1, hz_t⟩) ⟨hu_mem, mem_univ _⟩
            (u, ⟨z₀.1.1.1, hz₀_t⟩) ⟨hu_mem, mem_univ _⟩ hpair).le
          rw [Real.dist_eq] at hev_u
          have hscale : (L_mid - L_0) v = ‖v‖ * (evalL (u, ⟨z.1.1.1, hz_t⟩) -
              evalL (u, ⟨z₀.1.1.1, hz₀_t⟩)) := by
            conv_lhs => rw [show v = ‖v‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']]
            simp only [sub_apply, map_smul, smul_eq_mul, L_mid, L_0, evalL,
              ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply]; rfl
          rw [hscale, Real.norm_eq_abs, abs_mul, abs_of_pos hv_pos, mul_comm]
          exact mul_le_mul_of_nonneg_right hev_u hv_pos.le
      have hpos : 0 < ε / (2 * C_in) + ε / (2 * C_in) := by positivity
      have hCin_lt : ‖P_in‖ < C_in := by dsimp [C_in]; linarith
      calc ‖L_z.comp P_in - L_0.comp P_in‖
        _ = ‖(L_z - L_0).comp P_in‖ := by rw [ContinuousLinearMap.sub_comp]
        _ ≤ ‖L_z - L_0‖ * ‖P_in‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖L_z - L_mid‖ + ‖L_mid - L_0‖) * ‖P_in‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (norm_nonneg _)
        _ ≤ (ε / (2 * C_in) + ε / (2 * C_in)) * ‖P_in‖ :=
            mul_le_mul_of_nonneg_right (add_le_add h1_norm h2_norm) (norm_nonneg _)
        _ < (ε / (2 * C_in) + ε / (2 * C_in)) * C_in := mul_lt_mul_of_pos_left hCin_lt hpos
        _ = ε := by
            have hCin : C_in ≠ 0 := by dsimp [C_in]; positivity
            field_simp; norm_num
    exact ((hterm1.add hterm2).sub
      (continuousOn_const : ContinuousOn (fun _ : (ℝ × P × ℝ) × ℝ ↦ P_r) W)).congr fun z hz ↦ by
      have hzt := Ioo_subset_Icc_self hz.1.1
      simp only [dG, Pi.add_apply, Pi.sub_apply]; rw [dite_eq_left hzt, dite_eq_left hzt]
  have hG_fderiv : ∀ z₀ ∈ W, HasFDerivAt G (dG z₀) z₀ := by
    intro z₀ hz₀
    have hz₀_t : z₀.1.1 ∈ Icc a b := Ioo_subset_Icc_self hz₀.1.1
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hV_z_cont : ContinuousAt
        (fun z : (ℝ × P × ℝ) × ℝ ↦
          Vext z.1.1 z.1.2.1 (ODE.nonautFlow (fun τ y ↦ Vext τ z.1.2.1 y) a b 0 z.2 z.1.1)) z₀ :=
      (hVext_cont.comp_continuousOn
        (((continuous_fst.comp continuous_fst).continuousOn :
            ContinuousOn (fun z : (ℝ × P × ℝ) × ℝ ↦ z.1.1) W).prodMk
          (((continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousOn :
              ContinuousOn (fun z : (ℝ × P × ℝ) × ℝ ↦ z.1.2.1) W).prodMk hX_cont))).continuousAt
        (hW_open.mem_nhds hz₀)
    obtain ⟨δ₁, hδ₁, hV_near⟩ := Metric.continuousAt_iff.mp hV_z_cont (c / 2) (half_pos hc)
    let L₂ : ((ℝ × P × ℝ) × ℝ) →L[ℝ] ℝ :=
      (((ContinuousLinearMap.snd ℝ P ℝ).comp
          ((ContinuousMap.evalCLM (R := ℝ) (⟨z₀.1.1, hz₀_t⟩ : Icc a b)).comp
            (fderiv ℝ Φ₀ (z₀.1.2.1, z₀.2)))).comp P_in) - P_r
    have hsp_diff : HasFDerivAt
        (fun z : (ℝ × P × ℝ) × ℝ ↦
          (Φ₀ (z.1.2.1, z.2) ⟨z₀.1.1, hz₀_t⟩).2 - z.1.2.2) L₂ z₀ :=
      (((ContinuousLinearMap.snd ℝ P ℝ).hasFDerivAt.comp z₀
        ((ContinuousMap.evalCLM (R := ℝ) (⟨z₀.1.1, hz₀_t⟩ : Icc a b)).hasFDerivAt.comp z₀
          ((hΦ₀_cd1.differentiable one_ne_zero (P_in z₀)).hasFDerivAt.comp z₀
            P_in.hasFDerivAt))).sub P_r.hasFDerivAt)
    have hsp_o :=
      (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hsp_diff)) (half_pos hc)
    obtain ⟨δ₂, hδ₂, hW_ball⟩ := Metric.isOpen_iff.mp hW_open z₀ hz₀
    filter_upwards [Metric.ball_mem_nhds z₀ (lt_min hδ₁ hδ₂), hsp_o] with z hz_ball hz_sp
    have hz_W : z ∈ W := hW_ball (Metric.ball_subset_ball (min_le_right _ _) hz_ball)
    have hz_t : z.1.1 ∈ Icc a b := Ioo_subset_Icc_self hz_W.1.1
    have htime_eq : G z -
        ((Φ₀ (z.1.2.1, z.2) ⟨z₀.1.1, hz₀_t⟩).2 - z.1.2.2) =
        ∫ τ in z₀.1.1..z.1.1,
          Vext τ z.1.2.1 (ODE.nonautFlow (fun s y ↦ Vext s z.1.2.1 y) a b 0 z.2 τ) := by
      have h1 := ODE.nonautFlow_eq_integral h0_ab (hV_c_ab z.1.2.1) (hV_l_ab z.1.2.1) z.2 hz_t
      have h2 := ODE.nonautFlow_eq_integral h0_ab (hV_c_ab z.1.2.1) (hV_l_ab z.1.2.1) z.2 hz₀_t
      have h3 : (Φ₀ (z.1.2.1, z.2) ⟨z₀.1.1, hz₀_t⟩).2 =
          ODE.nonautFlow (fun s y ↦ Vext s z.1.2.1 y) a b 0 z.2 z₀.1.1 := by
        simp [Φ₀, hflow_lift h0_ab hz₀_t]
      dsimp only [G]; rw [h3, h1, h2]
      have hint1 : IntervalIntegrable
          (fun τ ↦ Vext τ z.1.2.1 (ODE.nonautFlow (fun s y ↦ Vext s z.1.2.1 y) a b 0 z.2 τ))
          MeasureTheory.volume 0 z₀.1.1 :=
        ((hV_c_ab z.1.2.1).comp (continuousOn_id.prodMk
          (ODE.continuousOn_nonautFlow h0_ab (hV_c_ab z.1.2.1) (hV_l_ab z.1.2.1) z.2))
          fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono (uIcc_subset_Icc h0_ab hz₀_t) |>.intervalIntegrable
      have hint2 : IntervalIntegrable
          (fun τ ↦ Vext τ z.1.2.1 (ODE.nonautFlow (fun s y ↦ Vext s z.1.2.1 y) a b 0 z.2 τ))
          MeasureTheory.volume z₀.1.1 z.1.1 :=
        ((hV_c_ab z.1.2.1).comp (continuousOn_id.prodMk
          (ODE.continuousOn_nonautFlow h0_ab (hV_c_ab z.1.2.1) (hV_l_ab z.1.2.1) z.2))
          fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono (uIcc_subset_Icc hz₀_t hz_t) |>.intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring
    have htime_est : ‖(∫ τ in z₀.1.1..z.1.1,
          Vext τ z.1.2.1 (ODE.nonautFlow (fun s y ↦ Vext s z.1.2.1 y) a b 0 z.2 τ)) -
        Vext z₀.1.1 z₀.1.2.1 (ODE.nonautFlow (fun s y ↦ Vext s z₀.1.2.1 y) a b 0 z₀.2 z₀.1.1) *
          (z.1.1 - z₀.1.1)‖ ≤ c / 2 * ‖z - z₀‖ := by
      have hint_z : IntervalIntegrable
          (fun τ ↦ Vext τ z.1.2.1 (ODE.nonautFlow (fun s y ↦ Vext s z.1.2.1 y) a b 0 z.2 τ))
          MeasureTheory.volume z₀.1.1 z.1.1 :=
        (((hV_c_ab z.1.2.1).comp (continuousOn_id.prodMk
          (ODE.continuousOn_nonautFlow h0_ab (hV_c_ab z.1.2.1) (hV_l_ab z.1.2.1) z.2))
          fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono (uIcc_subset_Icc hz₀_t hz_t)).intervalIntegrable
      rw [show Vext z₀.1.1 z₀.1.2.1
          (ODE.nonautFlow (fun s y ↦ Vext s z₀.1.2.1 y) a b 0 z₀.2 z₀.1.1) * (z.1.1 - z₀.1.1) =
          ∫ _ in z₀.1.1..z.1.1,
            Vext z₀.1.1 z₀.1.2.1
              (ODE.nonautFlow (fun s y ↦ Vext s z₀.1.2.1 y) a b 0 z₀.2 z₀.1.1) by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm],
        ← intervalIntegral.integral_sub hint_z continuousOn_const.intervalIntegrable]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c / 2)
        (f := fun τ ↦
          Vext τ z.1.2.1 (ODE.nonautFlow (fun s y ↦ Vext s z.1.2.1 y) a b 0 z.2 τ) -
            Vext z₀.1.1 z₀.1.2.1
              (ODE.nonautFlow (fun s y ↦ Vext s z₀.1.2.1 y) a b 0 z₀.2 z₀.1.1))
        fun τ hτ ↦ ?_).trans ?_
      · have hτ_abs : |τ - z₀.1.1| ≤ |z.1.1 - z₀.1.1| :=
          abs_sub_le_of_mem_uIcc (uIoc_subset_uIcc hτ)
        have hdist_τ : dist ((τ, z.1.2.1, z.1.2.2), z.2) z₀ < δ₁ := by
          have hb1 : dist z z₀ < δ₁ :=
            Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hz_ball)
          rw [dist_eq_norm, Prod.norm_def, Prod.norm_def] at hb1 ⊢
          have h1 : ‖τ - z₀.1.1‖ ≤ ‖z.1.1 - z₀.1.1‖ := by simpa [Real.norm_eq_abs] using hτ_abs
          exact lt_of_le_of_lt (max_le_max_right _ (max_le_max_right _ h1)) hb1
        have hv := hV_near hdist_τ; rw [Real.dist_eq] at hv
        simpa only [Real.norm_eq_abs] using hv.le
      · rw [← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _))
          (by positivity : 0 ≤ c / 2)
    have hdG_apply : dG z₀ (z - z₀) =
        Vext z₀.1.1 z₀.1.2.1 (ODE.nonautFlow (fun s y ↦ Vext s z₀.1.2.1 y) a b 0 z₀.2 z₀.1.1) *
          (z.1.1 - z₀.1.1) + L₂ (z - z₀) := by
      dsimp only [dG]; rw [dite_eq_left hz₀_t]
      simp [L₂, P_t, mul_comm, add_sub_assoc]
    have hG0 : G z₀ = (Φ₀ (z₀.1.2.1, z₀.2) ⟨z₀.1.1, hz₀_t⟩).2 - z₀.1.2.2 := by
      simp [G, Φ₀, hflow_lift h0_ab hz₀_t]
    rw [hdG_apply, ← sub_sub,
      show G z - G z₀ - Vext z₀.1.1 z₀.1.2.1
          (ODE.nonautFlow (fun s y ↦ Vext s z₀.1.2.1 y) a b 0 z₀.2 z₀.1.1) * (z.1.1 - z₀.1.1) -
        L₂ (z - z₀) =
        ((G z - ((Φ₀ (z.1.2.1, z.2) ⟨z₀.1.1, hz₀_t⟩).2 - z.1.2.2)) -
          Vext z₀.1.1 z₀.1.2.1
            (ODE.nonautFlow (fun s y ↦ Vext s z₀.1.2.1 y) a b 0 z₀.2 z₀.1.1) * (z.1.1 - z₀.1.1)) +
        (((Φ₀ (z.1.2.1, z.2) ⟨z₀.1.1, hz₀_t⟩).2 - z.1.2.2) - G z₀ - L₂ (z - z₀)) by ring,
      htime_eq, hG0]
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ c / 2 * ‖z - z₀‖ + c / 2 * ‖z - z₀‖ := add_le_add htime_est hz_sp
      _ = c * ‖z - z₀‖ := by ring
  have hG_cd : ContDiffOn ℝ 1 G W := fun z hz ↦ by
    have hat : ContDiffAt ℝ 1 G z := by
      rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1) by rfl, contDiffAt_succ_iff_hasFDerivAt]
      exact ⟨dG, ⟨W, hW_open.mem_nhds hz, hG_fderiv⟩,
        contDiffAt_zero.mpr ⟨W, hW_open.mem_nhds hz, hdG_cont⟩⟩
    exact hat.contDiffWithinAt
  intro q₀ hq₀
  let y₀ : ℝ := ODE.nonautFlow (fun τ y ↦ Vext τ q₀.2.1 y) a b q₀.1 q₀.2.2 0
  have hq₀_ab : q₀.1 ∈ Icc a b := Ioo_subset_Icc_self (hsub_ab hq₀.1)
  have hz₀_W : (q₀, y₀) ∈ W := ⟨⟨hsub_ab hq₀.1, ⟨mem_univ _, mem_univ _⟩⟩, mem_univ _⟩
  have hGz₀ : G (q₀, y₀) = 0 := by
    dsimp only [G, y₀]
    rw [ODE.nonautFlow_inv hq₀_ab h0_ab (hV_c_ab q₀.2.1) (hV_l_ab q₀.2.1) q₀.2.2, sub_self]
  have hcd_slice (t₀ s : ℝ) (ht₀ : t₀ ∈ Icc a b) (hs : s ∈ Icc a b) (η : P) :
      ContDiff ℝ 1 (fun y : ℝ ↦ ODE.nonautFlow (fun τ w ↦ Vext τ η w) a b t₀ y s) := by
    have hsm (τ : ℝ) : ContDiff ℝ 1 (Vext τ η) :=
      (hVext_smooth τ).comp (contDiff_const.prodMk contDiff_id)
    have hder : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (Vext p.1 η) p.2) (Icc a b ×ˢ univ) := by
      have hfd_r : Continuous (fun p : ℝ × ℝ ↦
          fderiv ℝ (Function.uncurry (Vext p.1)) (η, p.2) (0, 1)) :=
        (hVext_fd_cont.comp
          (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).clm_apply
          continuous_const
      refine hfd_r.continuousOn.congr fun p _ ↦ ?_
      have hline : HasDerivAt (fun w : ℝ ↦ (η, w)) ((0 : P), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 η).prodMk (hasDerivAt_id p.2)
      exact (((hVext_smooth p.1).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
        p.2 hline).deriv
    simpa using ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ht₀ hs (fun τ _ ↦ by simpa using hsm τ)
      (iter_le1_continuousOn (hV_c_ab η) (fun τ _ ↦ hsm τ) hder) (hV_l_ab η)
  have hinv_y : (fderiv ℝ G (q₀, y₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × P × ℝ) ℝ).IsInvertible := by
    have hslice_y : HasDerivAt (fun y : ℝ ↦ G (q₀, y))
        ((dG (q₀, y₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × P × ℝ) ℝ) 1) y₀ :=
      ((hG_fderiv (q₀, y₀) hz₀_W).comp y₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) q₀ y₀)).hasDerivAt
    have hdG_eq : fderiv ℝ G (q₀, y₀) = dG (q₀, y₀) := (hG_fderiv (q₀, y₀) hz₀_W).fderiv
    have hy_ne : (fderiv ℝ G (q₀, y₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × P × ℝ) ℝ) 1 ≠ 0 := by
      rw [hdG_eq, ← hslice_y.deriv]
      let fwd : ℝ → ℝ := fun y ↦ ODE.nonautFlow (fun τ w ↦ Vext τ q₀.2.1 w) a b 0 y q₀.1
      let bwd : ℝ → ℝ := fun r ↦ ODE.nonautFlow (fun τ w ↦ Vext τ q₀.2.1 w) a b q₀.1 r 0
      have hd_sub : deriv (fun y : ℝ ↦ G (q₀, y)) y₀ = deriv fwd y₀ :=
        ((hasDerivAt_of_contDiff1_real (hcd_slice 0 q₀.1 h0_ab hq₀_ab q₀.2.1) y₀).sub_const
          q₀.2.2).deriv
      rw [hd_sub]
      have hcomp_id : bwd ∘ fwd = id := funext fun y ↦
        ODE.nonautFlow_inv h0_ab hq₀_ab (hV_c_ab q₀.2.1) (hV_l_ab q₀.2.1) y
      have hchain := (hasDerivAt_of_contDiff1_real
        (hcd_slice q₀.1 0 hq₀_ab h0_ab q₀.2.1) (fwd y₀)).comp y₀
        (hasDerivAt_of_contDiff1_real (hcd_slice 0 q₀.1 h0_ab hq₀_ab q₀.2.1) y₀)
      rw [hcomp_id] at hchain
      exact right_ne_zero_of_mul ((hchain.unique (hasDerivAt_id y₀)).symm ▸ one_ne_zero)
    set L_y : ℝ →L[ℝ] ℝ := fderiv ℝ G (q₀, y₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × P × ℝ) ℝ
    set c : ℝ := L_y 1
    have hL_eq : L_y = (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hy_ne) : ℝ →L[ℝ] ℝ) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv : L_y v = v * c := by
        calc L_y v = L_y (v • (1 : ℝ)) := by simp
          _ = v * c := by rw [map_smul, smul_eq_mul]
      simp [hv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hy_ne), hL_eq.symm⟩
  obtain ⟨U, hU_open, hq₀_U, hψ_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hG_cd hW_open hz₀_W one_ne_zero hinv_y
  set ψ := (hG_cd.contDiffAt (hW_open.mem_nhds hz₀_W)).implicitFunction one_ne_zero hinv_y
  have hev_imp := (hG_cd.contDiffAt (hW_open.mem_nhds hz₀_W)).eventually_apply_implicitFunction
    one_ne_zero hinv_y
  rw [hGz₀] at hev_imp
  have hat_ext : ContDiffAt ℝ 1
      (fun q : ℝ × P × ℝ ↦ ODE.nonautFlow (fun τ w ↦ Vext τ q.2.1 w) a b q.1 q.2.2 0) q₀ := by
    refine (hψ_cd.contDiffAt (hU_open.mem_nhds hq₀_U)).congr_of_eventuallyEq ?_
    filter_upwards [hev_imp, (isOpen_Ioo.preimage continuous_fst).mem_nhds (hsub_ab hq₀.1)] with
      q hGq hq_ab
    have hq_mem : q.1 ∈ Icc a b := Ioo_subset_Icc_self hq_ab
    have hfwd : ODE.nonautFlow (fun τ w ↦ Vext τ q.2.1 w) a b 0 (ψ q) q.1 = q.2.2 :=
      sub_eq_zero.mp hGq
    calc ODE.nonautFlow (fun τ w ↦ Vext τ q.2.1 w) a b q.1 q.2.2 0
      _ = ODE.nonautFlow (fun τ w ↦ Vext τ q.2.1 w) a b q.1
            (ODE.nonautFlow (fun τ w ↦ Vext τ q.2.1 w) a b 0 (ψ q) q.1) 0 := by rw [hfwd]
      _ = ψ q := ODE.nonautFlow_inv h0_ab hq_mem (hV_c_ab q.2.1) (hV_l_ab q.2.1) (ψ q)
  refine hat_ext.contDiffWithinAt.congr (fun q hq ↦ ?_) ?_
  · exact (hflow_agree hq.1 ⟨le_rfl, hT.le⟩ q.2.1 q.2.2).symm
  · exact (hflow_agree hq₀.1 ⟨le_rfl, hT.le⟩ q₀.2.1 q₀.2.2).symm

end JointRegularity

end KineticTransport
