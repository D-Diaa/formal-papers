/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.SchwartzPolynomialGrowth
public import PaperLib.Probability.MonteCarlo.Ergodicity
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Multilevel Markovian Stochastic Approximation Models, Kernel Couplings, and Weighted Norms

Paper-independent foundational definitions and inequalities (under standard Lean axioms) for
reprojected single-level and coupled multilevel Markovian stochastic approximation, Markovian kernel
couplings, weighted function and kernel norms, explicit Poisson equation series, and coupled
multilevel Central Limit Theorem asymptotic variances:

1. **Reprojected single-level and coupled multilevel Markovian stochastic approximation**:
   step-size sequence conditions (`PaperLib.ProbabilityTheory.IsStepSizeSeq`), expanding sequences
   of compact reprojection sets (`PaperLib.ProbabilityTheory.IsExpandingProjections`), reprojected
   update maps and trajectories (`PaperLib.ProbabilityTheory.msaReprojStep`,
   `PaperLib.ProbabilityTheory.msaReprojTrajectory`,
   `PaperLib.ProbabilityTheory.coupledMsaReprojStep`,
   `PaperLib.ProbabilityTheory.coupledMsaReprojTrajectory`), and the telescoping sum identity
   (`PaperLib.ProbabilityTheory.telescoping_sum_Icc`).
2. **Markovian kernel couplings**: kernel-level couplings
   (`PaperLib.ProbabilityTheory.IsKernelCoupling`), the independent product kernel coupling
   (`PaperLib.ProbabilityTheory.isKernelCoupling_parallelComp`), and preservation of marginal
   invariance under Markovian couplings
   (`PaperLib.ProbabilityTheory.invariant_fst_of_isKernelCoupling`,
   `PaperLib.ProbabilityTheory.invariant_snd_of_isKernelCoupling`).
3. **Weighted function and kernel norms**: complementary `BddAbove`-form lemmas for
   `ProbabilityTheory.weightedSupNorm` (`PaperLib.ProbabilityTheory.weightedSupNorm_zero`,
   `PaperLib.ProbabilityTheory.abs_apply_le_weightedSupNorm_mul`,
   `PaperLib.ProbabilityTheory.bddAbove_weightedSupNorm_of_le`), together with the $W$-weighted
   kernel norm (`PaperLib.ProbabilityTheory.kernelWeightedNorm`) built on
   `ProbabilityTheory.weightedTVDist` and its Markov operator expectation difference bound
   (`PaperLib.ProbabilityTheory.abs_markovOpFun_sub_le`).
4. **Poisson equation series and coupled asymptotic variance**: the formal Poisson equation
   series (`PaperLib.ProbabilityTheory.poissonSol`), the coupled multilevel CLT asymptotic variance
   functional (`PaperLib.ProbabilityTheory.asymptoticVariance`), and its symmetric two-term
   algebraic decomposition (`PaperLib.ProbabilityTheory.asymptoticVariance_eq_add_split`).
5. **Multilevel Markovian stochastic approximation system carrier**:
   `PaperLib.ProbabilityTheory.MultilevelMarkovSA` on canonical `MeasureTheory.Measure` and
   `ProbabilityTheory.Kernel` carriers.

## Main definitions

* `PaperLib.ProbabilityTheory.IsStepSizeSeq`,
  `PaperLib.ProbabilityTheory.IsExpandingProjections`,
  `PaperLib.ProbabilityTheory.msaReprojStep`,
  `PaperLib.ProbabilityTheory.msaReprojTrajectory`,
  `PaperLib.ProbabilityTheory.coupledMsaReprojStep`,
  `PaperLib.ProbabilityTheory.coupledMsaReprojTrajectory`.
* `PaperLib.ProbabilityTheory.IsKernelCoupling`.
* `PaperLib.ProbabilityTheory.kernelWeightedNorm`.
* `PaperLib.ProbabilityTheory.poissonSol`,
  `PaperLib.ProbabilityTheory.asymptoticVariance`,
  `PaperLib.ProbabilityTheory.MultilevelMarkovSA`,
  `PaperLib.ProbabilityTheory.MultilevelMarkovSA.h`,
  `PaperLib.ProbabilityTheory.MultilevelMarkovSA.hLevel`.

## Main results

* `PaperLib.ProbabilityTheory.isExpandingProjections_Icc_univ`,
  `PaperLib.ProbabilityTheory.telescoping_sum_Icc`.
* `PaperLib.ProbabilityTheory.isKernelCoupling_iff`,
  `PaperLib.ProbabilityTheory.isKernelCoupling_parallelComp`,
  `PaperLib.ProbabilityTheory.invariant_fst_of_isKernelCoupling`,
  `PaperLib.ProbabilityTheory.invariant_snd_of_isKernelCoupling`.
* `PaperLib.ProbabilityTheory.weightedSupNorm_zero`,
  `PaperLib.ProbabilityTheory.abs_apply_le_weightedSupNorm_mul`,
  `PaperLib.ProbabilityTheory.bddAbove_weightedSupNorm_of_le`.
* `PaperLib.ProbabilityTheory.kernelWeightedNorm_nonneg`,
  `PaperLib.ProbabilityTheory.kernelWeightedNorm_self`,
  `PaperLib.ProbabilityTheory.kernelWeightedNorm_le_iff`,
  `PaperLib.ProbabilityTheory.abs_markovOpFun_sub_le`.
* `PaperLib.ProbabilityTheory.asymptoticVariance_eq_add_split`.

## References

* M. B. Nevel'son and R. Z. Has'minskiĭ, *Stochastic Approximation and Recursive Estimation*,
  American Mathematical Society (1976), doi:10.1090/mmono/047.
* C. Andrieu, É. Moulines, and P. Priouret, *Stability of Stochastic Approximation under Verifiable
  Conditions*, SIAM J. Control Optim. 44(1), 283–312 (2005), doi:10.1137/s0363012902417267.
* M. B. Giles, *Multilevel Monte Carlo Path Simulation*, Oper. Res. 56(3), 607–617 (2008),
  doi:10.1287/opre.1070.0496.
* N. Frikha, *Multi-level stochastic approximation algorithms*, Ann. Appl. Probab. 26(2), 933–985
  (2016), doi:10.1214/15-aap1109.

## Tags

stochastic approximation, multilevel Monte Carlo, Markov kernel coupling, weighted norm, Poisson
equation, asymptotic variance
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti
open scoped BigOperators ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Reprojected Single-Level and Coupled Multilevel Markovian Stochastic Approximation -/

section ReprojectedMSA

/-- Step-size sequence condition for Markovian stochastic approximation: $\gamma_n > 0$ for all
$n \ge 1$, $\sum_{n \ge 1} \gamma_n = \infty$, $\sum_{n \ge 1} \gamma_n^2 < \infty$, and
$\log(\gamma_{n+1} / \gamma_n) = o(\gamma_{n+1})$. -/
def IsStepSizeSeq (γ : ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, 0 < γ n) ∧
    Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, γ n) atTop atTop ∧
    Summable (fun n ↦ (γ (n + 1)) ^ 2) ∧
    Tendsto (fun n ↦ Real.log (γ (n + 1) / γ n) / γ (n + 1)) atTop (𝓝 0)

/-- Definitional unfolding of `IsStepSizeSeq`. -/
theorem isStepSizeSeq_def (γ : ℕ → ℝ) :
    IsStepSizeSeq γ =
      ((∀ n ≥ 1, 0 < γ n) ∧
        Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, γ n) atTop atTop ∧
        Summable (fun n ↦ (γ (n + 1)) ^ 2) ∧
        Tendsto (fun n ↦ Real.log (γ (n + 1) / γ n) / γ (n + 1)) atTop (𝓝 0)) := by
  rfl

/-- Characterization of `IsStepSizeSeq`. -/
theorem isStepSizeSeq_iff {γ : ℕ → ℝ} :
    IsStepSizeSeq γ ↔
      (∀ n ≥ 1, 0 < γ n) ∧
        Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, γ n) atTop atTop ∧
        Summable (fun n ↦ (γ (n + 1)) ^ 2) ∧
        Tendsto (fun n ↦ Real.log (γ (n + 1) / γ n) / γ (n + 1)) atTop (𝓝 0) := by
  rfl

/-- Positivity of step sizes in `IsStepSizeSeq` for `n ≥ 1`. -/
theorem IsStepSizeSeq.pos {γ : ℕ → ℝ} (hγ : IsStepSizeSeq γ) {n : ℕ} (hn : 1 ≤ n) :
    0 < γ n :=
  hγ.1 n hn

/-- Divergence of partial sums of a step-size sequence `IsStepSizeSeq`. -/
theorem IsStepSizeSeq.tendsto_sum {γ : ℕ → ℝ} (hγ : IsStepSizeSeq γ) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, γ n) atTop atTop :=
  hγ.2.1

/-- Square-summability of a step-size sequence `IsStepSizeSeq`. -/
theorem IsStepSizeSeq.summable_sq {γ : ℕ → ℝ} (hγ : IsStepSizeSeq γ) :
    Summable (fun n ↦ (γ (n + 1)) ^ 2) :=
  hγ.2.2.1

/-- Asymptotic slow-variation condition of a step-size sequence `IsStepSizeSeq`. -/
theorem IsStepSizeSeq.tendsto_log_div {γ : ℕ → ℝ} (hγ : IsStepSizeSeq γ) :
    Tendsto (fun n ↦ Real.log (γ (n + 1) / γ n) / γ (n + 1)) atTop (𝓝 0) :=
  hγ.2.2.2

/-- Expanding sequence of compact reprojection sets $(\mathscr{K}_n)_{n \ge 0}$ covering
$\Theta \subseteq \mathbb{R}$. -/
def IsExpandingProjections (Θ : Set ℝ) (Kproj : ℕ → Set ℝ) : Prop :=
  (∀ n, Kproj n ⊆ Θ) ∧ (∀ n, IsCompact (Kproj n)) ∧ Monotone Kproj ∧ (⋃ n, Kproj n) = Θ

/-- Definitional unfolding of `IsExpandingProjections`. -/
theorem isExpandingProjections_def (Θ : Set ℝ) (Kproj : ℕ → Set ℝ) :
    IsExpandingProjections Θ Kproj =
      ((∀ n, Kproj n ⊆ Θ) ∧ (∀ n, IsCompact (Kproj n)) ∧ Monotone Kproj ∧
        (⋃ n, Kproj n) = Θ) := by
  rfl

/-- Characterization of `IsExpandingProjections`. -/
theorem isExpandingProjections_iff {Θ : Set ℝ} {Kproj : ℕ → Set ℝ} :
    IsExpandingProjections Θ Kproj ↔
      (∀ n, Kproj n ⊆ Θ) ∧ (∀ n, IsCompact (Kproj n)) ∧ Monotone Kproj ∧
        (⋃ n, Kproj n) = Θ := by
  rfl

/-- Inclusion of each reprojection set `Kproj n` in `Θ`. -/
theorem IsExpandingProjections.subset {Θ : Set ℝ} {Kproj : ℕ → Set ℝ}
    (hK : IsExpandingProjections Θ Kproj) (n : ℕ) : Kproj n ⊆ Θ :=
  hK.1 n

/-- Compactness of each reprojection set `Kproj n`. -/
theorem IsExpandingProjections.isCompact {Θ : Set ℝ} {Kproj : ℕ → Set ℝ}
    (hK : IsExpandingProjections Θ Kproj) (n : ℕ) : IsCompact (Kproj n) :=
  hK.2.1 n

/-- Monotonicity of an expanding sequence of reprojection sets. -/
theorem IsExpandingProjections.monotone {Θ : Set ℝ} {Kproj : ℕ → Set ℝ}
    (hK : IsExpandingProjections Θ Kproj) : Monotone Kproj :=
  hK.2.2.1

/-- Union coverage property of an expanding sequence of reprojection sets. -/
theorem IsExpandingProjections.iUnion_eq {Θ : Set ℝ} {Kproj : ℕ → Set ℝ}
    (hK : IsExpandingProjections Θ Kproj) : (⋃ n, Kproj n) = Θ :=
  hK.2.2.2

/-- The symmetric closed intervals $[-n, n]$ form an expanding sequence of compact reprojection
sets covering $\mathbb{R}$. -/
theorem isExpandingProjections_Icc_univ :
    IsExpandingProjections (Set.univ : Set ℝ) (fun n : ℕ ↦ Set.Icc (-(n : ℝ)) (n : ℝ)) := by
  refine ⟨fun _ ↦ Set.subset_univ _, fun _ ↦ isCompact_Icc, ?_, ?_⟩
  · intro m n hmn x ⟨hx1, hx2⟩
    have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨by linarith, by linarith⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, neg_le_of_abs_le hn, le_of_abs_le hn⟩

/-- Single reprojected Markovian stochastic approximation update step from state $(\theta, \psi)$
with step size $\gamma$, drift field $H : \mathbb{R} \times X \to \mathbb{R}$, innovation $x$,
initial anchor $\theta_0$, and reprojection sets $(\mathscr{K}_k)_{k \ge 0}$. -/
def msaReprojStep {X : Type*} (H : ℝ → X → ℝ) (Kproj : ℕ → Set ℝ) (θ₀ : ℝ) (γ : ℝ)
    (state : ℝ × ℕ) (x : X) : ℝ × ℕ := by
  classical
  exact
    let θ_half := state.1 + γ * H state.1 x
    if θ_half ∈ Kproj state.2 then (θ_half, state.2) else (θ₀, state.2 + 1)

/-- Evaluation of `msaReprojStep` when the tentative iterate lies inside the current projection
set. -/
theorem msaReprojStep_of_mem {X : Type*} {H : ℝ → X → ℝ} {Kproj : ℕ → Set ℝ} {θ₀ γ : ℝ}
    {state : ℝ × ℕ} {x : X} (h : state.1 + γ * H state.1 x ∈ Kproj state.2) :
    msaReprojStep H Kproj θ₀ γ state x = (state.1 + γ * H state.1 x, state.2) := by
  classical
  simp [msaReprojStep, h]

/-- Evaluation of `msaReprojStep` when the tentative iterate exits the current projection set. -/
theorem msaReprojStep_of_not_mem {X : Type*} {H : ℝ → X → ℝ} {Kproj : ℕ → Set ℝ} {θ₀ γ : ℝ}
    {state : ℝ × ℕ} {x : X} (h : state.1 + γ * H state.1 x ∉ Kproj state.2) :
    msaReprojStep H Kproj θ₀ γ state x = (θ₀, state.2 + 1) := by
  classical
  simp [msaReprojStep, h]

/-- Iterative trajectory $(\theta_n, \psi_n)_{n \ge 0}$ of reprojected Markovian stochastic
approximation driven by innovation sequence $(X_n)_{n \ge 1}$. -/
def msaReprojTrajectory {X : Type*} (H : ℝ → X → ℝ) (Kproj : ℕ → Set ℝ) (θ₀ : ℝ) (γ : ℕ → ℝ)
    (Xseq : ℕ → X) : ℕ → ℝ × ℕ
  | 0 => (θ₀, 0)
  | n + 1 => msaReprojStep H Kproj θ₀ (γ (n + 1)) (msaReprojTrajectory H Kproj θ₀ γ Xseq n)
      (Xseq (n + 1))

/-- Initial value of `msaReprojTrajectory`. -/
@[simp]
theorem msaReprojTrajectory_zero {X : Type*} (H : ℝ → X → ℝ) (Kproj : ℕ → Set ℝ) (θ₀ : ℝ)
    (γ : ℕ → ℝ) (Xseq : ℕ → X) :
    msaReprojTrajectory H Kproj θ₀ γ Xseq 0 = (θ₀, 0) := by
  rfl

/-- One-step recursion for `msaReprojTrajectory`. -/
@[simp]
theorem msaReprojTrajectory_succ {X : Type*} (H : ℝ → X → ℝ) (Kproj : ℕ → Set ℝ) (θ₀ : ℝ)
    (γ : ℕ → ℝ) (Xseq : ℕ → X) (n : ℕ) :
    msaReprojTrajectory H Kproj θ₀ γ Xseq (n + 1) =
      msaReprojStep H Kproj θ₀ (γ (n + 1)) (msaReprojTrajectory H Kproj θ₀ γ Xseq n)
        (Xseq (n + 1)) := by
  rfl

/-- Telescoping identity $f(L) = f(0) + \sum_{l=1}^L (f(l) - f(l - 1))$ in an additive commutative
group. -/
theorem telescoping_sum_Icc {G : Type*} [AddCommGroup G] (f : ℕ → G) (L : ℕ) :
    f L = f 0 + ∑ l ∈ Finset.Icc 1 L, (f l - f (l - 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 L), ← add_assoc, ← ih]
    simp

/-- Single coupled multilevel Markovian stochastic approximation update step for adjacent levels. -/
def coupledMsaReprojStep {X : Type*} (H_fine H_coarse : ℝ → X → ℝ) (Kproj : ℕ → Set ℝ)
    (θ₀_fine θ₀_coarse : ℝ) (γ : ℝ) (state : ℝ × ℝ × ℕ) (xpair : X × X) : ℝ × ℝ × ℕ := by
  classical
  exact
    let θ_half := state.1 + γ * H_fine state.1 xpair.1
    let θbar_half := state.2.1 + γ * H_coarse state.2.1 xpair.2
    if θ_half ∈ Kproj state.2.2 ∧ θbar_half ∈ Kproj state.2.2 then
      (θ_half, θbar_half, state.2.2)
    else
      (θ₀_fine, θ₀_coarse, state.2.2 + 1)

/-- Evaluation of `coupledMsaReprojStep` when both tentative iterates stay in the current
projection set. -/
theorem coupledMsaReprojStep_of_mem {X : Type*} {H_fine H_coarse : ℝ → X → ℝ}
    {Kproj : ℕ → Set ℝ} {θ₀_fine θ₀_coarse γ : ℝ} {state : ℝ × ℝ × ℕ} {xpair : X × X}
    (h₁ : state.1 + γ * H_fine state.1 xpair.1 ∈ Kproj state.2.2)
    (h₂ : state.2.1 + γ * H_coarse state.2.1 xpair.2 ∈ Kproj state.2.2) :
    coupledMsaReprojStep H_fine H_coarse Kproj θ₀_fine θ₀_coarse γ state xpair =
      (state.1 + γ * H_fine state.1 xpair.1, state.2.1 + γ * H_coarse state.2.1 xpair.2,
        state.2.2) := by
  classical
  simp [coupledMsaReprojStep, h₁, h₂]

/-- Evaluation of `coupledMsaReprojStep` when at least one tentative iterate exits the current
projection set. -/
theorem coupledMsaReprojStep_of_not_mem {X : Type*} {H_fine H_coarse : ℝ → X → ℝ}
    {Kproj : ℕ → Set ℝ} {θ₀_fine θ₀_coarse γ : ℝ} {state : ℝ × ℝ × ℕ} {xpair : X × X}
    (h : ¬ (state.1 + γ * H_fine state.1 xpair.1 ∈ Kproj state.2.2 ∧
      state.2.1 + γ * H_coarse state.2.1 xpair.2 ∈ Kproj state.2.2)) :
    coupledMsaReprojStep H_fine H_coarse Kproj θ₀_fine θ₀_coarse γ state xpair =
      (θ₀_fine, θ₀_coarse, state.2.2 + 1) := by
  classical
  simp [coupledMsaReprojStep, h]

/-- Iterative trajectory $(\theta_{n, l}, \bar{\theta}_{n, l-1}, \psi_{n, l})_{n \ge 0}$ of coupled
multilevel Markovian stochastic approximation. -/
def coupledMsaReprojTrajectory {X : Type*} (H_fine H_coarse : ℝ → X → ℝ) (Kproj : ℕ → Set ℝ)
    (θ₀_fine θ₀_coarse : ℝ) (γ : ℕ → ℝ) (Xseq : ℕ → X × X) : ℕ → ℝ × ℝ × ℕ
  | 0 => (θ₀_fine, θ₀_coarse, 0)
  | n + 1 => coupledMsaReprojStep H_fine H_coarse Kproj θ₀_fine θ₀_coarse (γ (n + 1))
      (coupledMsaReprojTrajectory H_fine H_coarse Kproj θ₀_fine θ₀_coarse γ Xseq n)
      (Xseq (n + 1))

/-- Initial value of `coupledMsaReprojTrajectory`. -/
@[simp]
theorem coupledMsaReprojTrajectory_zero {X : Type*} (H_fine H_coarse : ℝ → X → ℝ)
    (Kproj : ℕ → Set ℝ) (θ₀_fine θ₀_coarse : ℝ) (γ : ℕ → ℝ) (Xseq : ℕ → X × X) :
    coupledMsaReprojTrajectory H_fine H_coarse Kproj θ₀_fine θ₀_coarse γ Xseq 0 =
      (θ₀_fine, θ₀_coarse, 0) := by
  rfl

/-- One-step recursion for `coupledMsaReprojTrajectory`. -/
@[simp]
theorem coupledMsaReprojTrajectory_succ {X : Type*} (H_fine H_coarse : ℝ → X → ℝ)
    (Kproj : ℕ → Set ℝ) (θ₀_fine θ₀_coarse : ℝ) (γ : ℕ → ℝ) (Xseq : ℕ → X × X) (n : ℕ) :
    coupledMsaReprojTrajectory H_fine H_coarse Kproj θ₀_fine θ₀_coarse γ Xseq (n + 1) =
      coupledMsaReprojStep H_fine H_coarse Kproj θ₀_fine θ₀_coarse (γ (n + 1))
        (coupledMsaReprojTrajectory H_fine H_coarse Kproj θ₀_fine θ₀_coarse γ Xseq n)
        (Xseq (n + 1)) := by
  rfl

end ReprojectedMSA

/-! ### 2. Markovian Kernel Couplings -/

section KernelCouplings

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Markovian kernel coupling condition: a transition kernel $\check{K}$ on $X \times Y$ couples
$K_1$ on $X$ and $K_2$ on $Y$ if for every $(x, y) \in X \times Y$, the measure
$\check{K}((x, y), \cdot)$ is a coupling of $K_1(x, \cdot)$ and $K_2(y, \cdot)$. -/
def IsKernelCoupling (Kcheck : Kernel (X × Y) (X × Y)) (K₁ : Kernel X X)
    (K₂ : Kernel Y Y) : Prop :=
  ∀ x y, IsCoupling (Kcheck (x, y)) (K₁ x) (K₂ y)

/-- Definitional unfolding of `IsKernelCoupling`. -/
theorem isKernelCoupling_def (Kcheck : Kernel (X × Y) (X × Y)) (K₁ : Kernel X X)
    (K₂ : Kernel Y Y) :
    IsKernelCoupling Kcheck K₁ K₂ = ∀ x y, IsCoupling (Kcheck (x, y)) (K₁ x) (K₂ y) := by
  rfl

/-- Marginal characterization of `IsKernelCoupling`. -/
theorem isKernelCoupling_iff {Kcheck : Kernel (X × Y) (X × Y)} {K₁ : Kernel X X}
    {K₂ : Kernel Y Y} :
    IsKernelCoupling Kcheck K₁ K₂ ↔
      ∀ x y, (Kcheck (x, y)).fst = K₁ x ∧ (Kcheck (x, y)).snd = K₂ y :=
  ⟨fun h x y ↦ ⟨(h x y).fst_eq, (h x y).snd_eq⟩,
   fun h x y ↦ ⟨(h x y).1, (h x y).2⟩⟩

/-- Pointwise measure coupling extracted from `IsKernelCoupling`. -/
theorem IsKernelCoupling.isCoupling {Kcheck : Kernel (X × Y) (X × Y)} {K₁ : Kernel X X}
    {K₂ : Kernel Y Y} (h : IsKernelCoupling Kcheck K₁ K₂) (x : X) (y : Y) :
    IsCoupling (Kcheck (x, y)) (K₁ x) (K₂ y) :=
  h x y

/-- First marginal of a Markovian kernel coupling agrees pointwise with `K₁`. -/
theorem IsKernelCoupling.fst_eq {Kcheck : Kernel (X × Y) (X × Y)} {K₁ : Kernel X X}
    {K₂ : Kernel Y Y} (h : IsKernelCoupling Kcheck K₁ K₂) (x : X) (y : Y) :
    (Kcheck (x, y)).fst = K₁ x :=
  (h x y).fst_eq

/-- Second marginal of a Markovian kernel coupling agrees pointwise with `K₂`. -/
theorem IsKernelCoupling.snd_eq {Kcheck : Kernel (X × Y) (X × Y)} {K₁ : Kernel X X}
    {K₂ : Kernel Y Y} (h : IsKernelCoupling Kcheck K₁ K₂) (x : X) (y : Y) :
    (Kcheck (x, y)).snd = K₂ y :=
  (h x y).snd_eq

/-- Independent product kernel $K_1 \parallel_k K_2$ is a valid Markovian coupling of $K_1$ and
$K_2$. -/
theorem isKernelCoupling_parallelComp (K₁ : Kernel X X) (K₂ : Kernel Y Y) [IsMarkovKernel K₁]
    [IsMarkovKernel K₂] : IsKernelCoupling (K₁ ∥ₖ K₂) K₁ K₂ := by
  rw [isKernelCoupling_iff]
  intro x y
  rw [Kernel.parallelComp_apply]
  exact ⟨Measure.fst_prod, Measure.snd_prod⟩

/-- First marginal of a $\check{K}$-invariant measure is $K_1$-invariant whenever $\check{K}$
couples $K_1$ and $K_2$. -/
theorem invariant_fst_of_isKernelCoupling {Kcheck : Kernel (X × Y) (X × Y)} {K₁ : Kernel X X}
    {K₂ : Kernel Y Y} (hcoup : IsKernelCoupling Kcheck K₁ K₂)
    {πcheck : Measure (X × Y)} (hinv : Kcheck.Invariant πcheck) :
    K₁.Invariant πcheck.fst := by
  ext A hA
  calc (⇑K₁ ∘ₘ πcheck.fst) A
      = ∫⁻ x, K₁ x A ∂πcheck.fst := Measure.bind_apply hA K₁.aemeasurable
    _ = ∫⁻ p, K₁ p.1 A ∂πcheck := by
        rw [Measure.fst, lintegral_map (K₁.measurable_coe hA) measurable_fst]
    _ = ∫⁻ p, Kcheck p (Prod.fst ⁻¹' A) ∂πcheck := by
        refine lintegral_congr fun p ↦ ?_
        rw [← Measure.fst_apply hA, hcoup.fst_eq p.1 p.2]
    _ = (⇑Kcheck ∘ₘ πcheck) (Prod.fst ⁻¹' A) :=
        (Measure.bind_apply (measurable_fst hA) Kcheck.aemeasurable).symm
    _ = πcheck.fst A := by rw [hinv.def, Measure.fst_apply hA]

/-- Second marginal of a $\check{K}$-invariant measure is $K_2$-invariant whenever $\check{K}$
couples $K_1$ and $K_2$. -/
theorem invariant_snd_of_isKernelCoupling {Kcheck : Kernel (X × Y) (X × Y)} {K₁ : Kernel X X}
    {K₂ : Kernel Y Y} (hcoup : IsKernelCoupling Kcheck K₁ K₂)
    {πcheck : Measure (X × Y)} (hinv : Kcheck.Invariant πcheck) :
    K₂.Invariant πcheck.snd := by
  ext A hA
  calc (⇑K₂ ∘ₘ πcheck.snd) A
      = ∫⁻ y, K₂ y A ∂πcheck.snd := Measure.bind_apply hA K₂.aemeasurable
    _ = ∫⁻ p, K₂ p.2 A ∂πcheck := by
        rw [Measure.snd, lintegral_map (K₂.measurable_coe hA) measurable_snd]
    _ = ∫⁻ p, Kcheck p (Prod.snd ⁻¹' A) ∂πcheck := by
        refine lintegral_congr fun p ↦ ?_
        rw [← Measure.snd_apply hA, hcoup.snd_eq p.1 p.2]
    _ = (⇑Kcheck ∘ₘ πcheck) (Prod.snd ⁻¹' A) :=
        (Measure.bind_apply (measurable_snd hA) Kcheck.aemeasurable).symm
    _ = πcheck.snd A := by rw [hinv.def, Measure.snd_apply hA]

end KernelCouplings

/-! ### 3. Weighted Function and Kernel Norms -/

section WeightedSupNorm

variable {E : Type*}

/-- The $W$-weighted supremum norm of the zero function is $0$. -/
@[simp]
theorem weightedSupNorm_zero (W : E → ℝ) : weightedSupNorm W (0 : E → ℝ) = 0 := by
  rw [weightedSupNorm_def]
  exact le_antisymm
    (Real.sSup_le (fun _ ⟨_, hx⟩ ↦ by simpa using hx.symm.le) le_rfl)
    (Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ by simpa using hx.symm.ge)

/-- Pointwise bound $|f(x)| \le |f|_W W(x)$ whenever $0 < W(x)$ and `BddAbove` holds. -/
theorem abs_apply_le_weightedSupNorm_mul {W : E → ℝ} (hW : ∀ x, 0 < W x) {f : E → ℝ}
    (hbdd : BddAbove (Set.range fun x ↦ |f x| / W x)) (x : E) :
    |f x| ≤ weightedSupNorm W f * W x := by
  rw [weightedSupNorm_def]
  exact (div_le_iff₀ (hW x)).mp (le_csSup hbdd ⟨x, rfl⟩)

/-- Boundedness of the ratio range when $|f(x)| \le C W(x)$ everywhere. -/
theorem bddAbove_weightedSupNorm_of_le {W : E → ℝ} (hW : ∀ x, 0 < W x) {f : E → ℝ} {C : ℝ}
    (hall : ∀ x, |f x| ≤ C * W x) : BddAbove (Set.range fun x ↦ |f x| / W x) :=
  ⟨C, by rintro _ ⟨x, rfl⟩; exact (div_le_iff₀ (hW x)).mpr (hall x)⟩

end WeightedSupNorm

section KernelWeightedNorm

variable {E : Type*} [MeasurableSpace E]

/-- $W$-weighted kernel norm $\sup_{x \in E} \frac{\|M_1(x, \cdot) - M_2(x, \cdot)\|_W}{W(x)}$
measuring the operator distance between two Markov kernels $M_1, M_2$ in weighted total variation
distance. -/
@[expose]
def kernelWeightedNorm (W : E → ℝ) (M₁ M₂ : Kernel E E) : ℝ :=
  ⨆ x : E, weightedTVDist W (M₁ x) (M₂ x) / W x

/-- Definitional unfolding of `kernelWeightedNorm`. -/
theorem kernelWeightedNorm_def (W : E → ℝ) (M₁ M₂ : Kernel E E) :
    kernelWeightedNorm W M₁ M₂ = ⨆ x : E, weightedTVDist W (M₁ x) (M₂ x) / W x := by
  rfl

/-- The $W$-weighted kernel norm between a kernel and itself is $0$. -/
@[simp]
theorem kernelWeightedNorm_self (W : E → ℝ) (M : Kernel E E) :
    kernelWeightedNorm W M M = 0 := by
  simp [kernelWeightedNorm_def, weightedTVDist_self]

/-- `kernelWeightedNorm` is always nonnegative when $W \ge 0$. -/
theorem kernelWeightedNorm_nonneg {W : E → ℝ} (hW : ∀ x, 0 ≤ W x) (M₁ M₂ : Kernel E E) :
    0 ≤ kernelWeightedNorm W M₁ M₂ :=
  Real.iSup_nonneg fun x ↦ div_nonneg (weightedTVDist_nonneg W (M₁ x) (M₂ x)) (hW x)

/-- Universal upper-bound characterization of `kernelWeightedNorm`. -/
theorem kernelWeightedNorm_le_iff [Nonempty E] {W : E → ℝ} (hW : ∀ x, 0 < W x)
    {M₁ M₂ : Kernel E E}
    (hbdd : BddAbove (Set.range fun x ↦ weightedTVDist W (M₁ x) (M₂ x) / W x))
    {C : ℝ} :
    kernelWeightedNorm W M₁ M₂ ≤ C ↔ ∀ x, weightedTVDist W (M₁ x) (M₂ x) ≤ C * W x := by
  refine ⟨fun hle x ↦ ?_, fun hall ↦ ?_⟩
  · exact ((div_le_iff₀ (hW x)).mp (le_ciSup hbdd x)).trans
      (mul_le_mul_of_nonneg_right hle (hW x).le)
  · exact ciSup_le fun x ↦ (div_le_iff₀ (hW x)).mpr (hall x)

/-- Kernel expectation difference bound $|M_1(f)(x) - M_2(f)(x)| \le
\|M_1 - M_2\|_W |f|_W W(x)$ for measurable $f$ with bounded $W$-weighted supremum norm. -/
theorem abs_markovOpFun_sub_le {W : E → ℝ} (hW : ∀ x, 0 < W x) {M₁ M₂ : Kernel E E}
    (hM : BddAbove (Set.range fun x ↦ weightedTVDist W (M₁ x) (M₂ x) / W x))
    (hWM₁ : ∀ x, Integrable W (M₁ x)) (hWM₂ : ∀ x, Integrable W (M₂ x))
    {f : E → ℝ} (hf_meas : Measurable f)
    (hf_bdd : BddAbove (Set.range fun x ↦ |f x| / W x)) (x : E) :
    |markovOpFun M₁ f x - markovOpFun M₂ f x| ≤
      kernelWeightedNorm W M₁ M₂ * weightedSupNorm W f * W x := by
  set c := weightedSupNorm W f
  have hc0 : 0 ≤ c := weightedSupNorm_nonneg W f fun y ↦ (hW y).le
  have hf_le : ∀ y, |f y| ≤ c * W y := fun y ↦ abs_apply_le_weightedSupNorm_mul hW hf_bdd y
  have htv : |markovOpFun M₁ f x - markovOpFun M₂ f x| ≤
      weightedTVDist (fun y ↦ c * W y) (M₁ x) (M₂ x) :=
    abs_integral_sub_le_weightedTVDist ((hWM₁ x).const_mul c) ((hWM₂ x).const_mul c) hf_meas hf_le
  rw [weightedTVDist_const_mul hc0 (hWM₁ x) (hWM₂ x)] at htv
  have hM_x : weightedTVDist W (M₁ x) (M₂ x) ≤ kernelWeightedNorm W M₁ M₂ * W x :=
    (div_le_iff₀ (hW x)).mp (le_ciSup hM x)
  calc |markovOpFun M₁ f x - markovOpFun M₂ f x|
      ≤ c * weightedTVDist W (M₁ x) (M₂ x) := htv
    _ ≤ c * (kernelWeightedNorm W M₁ M₂ * W x) := mul_le_mul_of_nonneg_left hM_x hc0
    _ = kernelWeightedNorm W M₁ M₂ * weightedSupNorm W f * W x := by ring

end KernelWeightedNorm

/-! ### 4. Poisson Equation Series and Coupled Asymptotic Variance -/

section PoissonAndVariance

variable {X : Type*} [MeasurableSpace X]

/-- Explicit Poisson equation solution series
$\widehat{\varphi}(x) = \sum_{n=0}^{\infty} \left\{ K^n(\varphi)(x) - \pi(\varphi) \right\}$
for a Markov kernel $K$ and invariant measure $\pi$. -/
@[expose]
def poissonSol (K : Kernel X X) (π : Measure X) (φ : X → ℝ) (x : X) : ℝ :=
  ∑' n : ℕ, (markovOpFun (K ^ n) φ x - ∫ y, φ y ∂π)

/-- Definitional unfolding of `poissonSol`. -/
theorem poissonSol_def (K : Kernel X X) (π : Measure X) (φ : X → ℝ) (x : X) :
    poissonSol K π φ x = ∑' n : ℕ, (markovOpFun (K ^ n) φ x - ∫ y, φ y ∂π) := by
  rfl

/-- Coupled multilevel CLT asymptotic variance functional:
$$\Sigma = -\frac{1}{2 d_1} \check{\pi}(\widehat{H}_1^2 \otimes 1 - K_1(\widehat{H}_1)^2 \otimes 1)
-\frac{1}{2 d_2} \check{\pi}(1 \otimes \widehat{H}_2^2 - 1 \otimes K_2(\widehat{H}_2)^2)
+\frac{2}{d_1 + d_2} \check{\pi}(\widehat{H}_1 \otimes \widehat{H}_2 -
K_1(\widehat{H}_1) \otimes K_2(\widehat{H}_2)).$$ -/
def asymptoticVariance (dh_fine dh_coarse : ℝ) (K_fine K_coarse : Kernel X X)
    (πcheck : Measure (X × X)) (Hhat_fine Hhat_coarse : X → ℝ) : ℝ :=
  -((2 * dh_fine)⁻¹) *
      ∫ p : X × X, ((Hhat_fine p.1) ^ 2 - (markovOpFun K_fine Hhat_fine p.1) ^ 2) ∂πcheck -
    ((2 * dh_coarse)⁻¹) *
      ∫ p : X × X, ((Hhat_coarse p.2) ^ 2 - (markovOpFun K_coarse Hhat_coarse p.2) ^ 2) ∂πcheck +
    2 * ((dh_fine + dh_coarse)⁻¹) *
      ∫ p : X × X, (Hhat_fine p.1 * Hhat_coarse p.2 -
        markovOpFun K_fine Hhat_fine p.1 * markovOpFun K_coarse Hhat_coarse p.2) ∂πcheck

/-- Definitional unfolding of `asymptoticVariance`. -/
theorem asymptoticVariance_def (dh_fine dh_coarse : ℝ) (K_fine K_coarse : Kernel X X)
    (πcheck : Measure (X × X)) (Hhat_fine Hhat_coarse : X → ℝ) :
    asymptoticVariance dh_fine dh_coarse K_fine K_coarse πcheck Hhat_fine Hhat_coarse =
      -((2 * dh_fine)⁻¹) *
          ∫ p : X × X, ((Hhat_fine p.1) ^ 2 - (markovOpFun K_fine Hhat_fine p.1) ^ 2) ∂πcheck -
        ((2 * dh_coarse)⁻¹) *
          ∫ p : X × X,
            ((Hhat_coarse p.2) ^ 2 - (markovOpFun K_coarse Hhat_coarse p.2) ^ 2) ∂πcheck +
        2 * ((dh_fine + dh_coarse)⁻¹) *
          ∫ p : X × X, (Hhat_fine p.1 * Hhat_coarse p.2 -
            markovOpFun K_fine Hhat_fine p.1 * markovOpFun K_coarse Hhat_coarse p.2) ∂πcheck := by
  rfl

/-- Symmetric two-term algebraic splitting of the coupled multilevel asymptotic variance. -/
theorem asymptoticVariance_eq_add_split (dh_fine dh_coarse : ℝ) (K_fine K_coarse : Kernel X X)
    (πcheck : Measure (X × X)) (Hhat_fine Hhat_coarse : X → ℝ) :
    asymptoticVariance dh_fine dh_coarse K_fine K_coarse πcheck Hhat_fine Hhat_coarse =
      (-((2 * dh_fine)⁻¹) *
          ∫ p : X × X, ((Hhat_fine p.1) ^ 2 - (markovOpFun K_fine Hhat_fine p.1) ^ 2) ∂πcheck +
        (dh_fine + dh_coarse)⁻¹ *
          ∫ p : X × X, (Hhat_fine p.1 * Hhat_coarse p.2 -
            markovOpFun K_fine Hhat_fine p.1 * markovOpFun K_coarse Hhat_coarse p.2) ∂πcheck) +
      (-((2 * dh_coarse)⁻¹) *
          ∫ p : X × X,
            ((Hhat_coarse p.2) ^ 2 - (markovOpFun K_coarse Hhat_coarse p.2) ^ 2) ∂πcheck +
        (dh_fine + dh_coarse)⁻¹ *
          ∫ p : X × X, (Hhat_fine p.1 * Hhat_coarse p.2 -
            markovOpFun K_fine Hhat_fine p.1 * markovOpFun K_coarse Hhat_coarse p.2) ∂πcheck) :=
  by rw [asymptoticVariance_def]; ring

end PoissonAndVariance

/-! ### 5. Multilevel Markovian Stochastic Approximation System -/

section System

/-- Complete mathematical specification of a multilevel Markovian stochastic approximation system
on a measurable space $(X, \mathscr{X})$ with reference measure $\mu$, exact and level-$l$
Markov kernels $K_\theta, K_{\theta, l}$, stationary measures $\pi_\theta, \pi_{\theta, l}$
(with densities $p_\theta, p_{\theta, l}$ w.r.t. $\mu$), estimating functions $H, H_l$, coupled
kernels $\check{K}_{\boldsymbol{\theta}, l}$, and coupled invariant measures
$\check{\pi}_{\boldsymbol{\theta}, l}$. -/
@[ext]
structure MultilevelMarkovSA (X : Type*) [MeasurableSpace X] where
  /-- Reference measure on $X$. -/
  refMeasure : Measure X
  /-- Exact-level Markov kernel $K_\theta$. -/
  K : ℝ → Kernel X X
  /-- Level-$l$ Markov kernel $K_{\theta, l}$ for $l \in \mathbb{N}$. -/
  KLevel : ℝ → ℕ → Kernel X X
  /-- Exact-level stationary probability measure $\pi_\theta$. -/
  pi : ℝ → Measure X
  /-- Level-$l$ stationary probability measure $\pi_{\theta, l}$. -/
  piLevel : ℝ → ℕ → Measure X
  /-- Exact-level density $\pi_\theta(x)$ w.r.t. `refMeasure`. -/
  piDens : ℝ → X → ℝ
  /-- Level-$l$ density $\pi_{\theta, l}(x)$ w.r.t. `refMeasure`. -/
  piLevelDens : ℝ → ℕ → X → ℝ
  /-- Exact-level estimating function $H(\theta, x)$. -/
  H : ℝ → X → ℝ
  /-- Level-$l$ estimating function $H_l(\theta, x)$. -/
  HLevel : ℝ → ℕ → X → ℝ
  /-- Adjacent-level coupled Markov kernel $\check{K}_{(\theta, \bar{\theta}), l}$ ($l \ge 1$). -/
  KCoupled : ℝ × ℝ → ℕ → Kernel (X × X) (X × X)
  /-- Invariant probability measure $\check{\pi}_{(\theta, \bar{\theta}), l}$ of `KCoupled`. -/
  piCoupled : ℝ × ℝ → ℕ → Measure (X × X)

/-- Exact-level mean drift $h(\theta) = \int_X H(\theta, x)\,\pi_\theta(dx)$. -/
def MultilevelMarkovSA.h {X : Type*} [MeasurableSpace X] (M : MultilevelMarkovSA X)
    (θ : ℝ) : ℝ :=
  ∫ x, M.H θ x ∂(M.pi θ)

/-- Definitional unfolding of `MultilevelMarkovSA.h`. -/
theorem MultilevelMarkovSA.h_def {X : Type*} [MeasurableSpace X] (M : MultilevelMarkovSA X)
    (θ : ℝ) : M.h θ = ∫ x, M.H θ x ∂(M.pi θ) := by
  rfl

/-- Level-$l$ mean drift $h_l(\theta) = \int_X H_l(\theta, x)\,\pi_{\theta, l}(dx)$. -/
def MultilevelMarkovSA.hLevel {X : Type*} [MeasurableSpace X] (M : MultilevelMarkovSA X)
    (θ : ℝ) (l : ℕ) : ℝ :=
  ∫ x, M.HLevel θ l x ∂(M.piLevel θ l)

/-- Definitional unfolding of `MultilevelMarkovSA.hLevel`. -/
theorem MultilevelMarkovSA.hLevel_def {X : Type*} [MeasurableSpace X] (M : MultilevelMarkovSA X)
    (θ : ℝ) (l : ℕ) : M.hLevel θ l = ∫ x, M.HLevel θ l x ∂(M.piLevel θ l) := by
  rfl

end System

end PaperLib.ProbabilityTheory
