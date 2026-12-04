module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.MarkovChain.Unichain
import TauCeti.Probability.Kernel.Matrix.Basic
import TauCeti.Probability.Process.MarkovChain

/-!
# Finite-State Markov Chains and Stochastic Approximation Trajectories

This module defines discrete-time constant-stepsize Markovian stochastic approximation iterates
and finite-state time-homogeneous Markov chain laws on probability spaces, establishing:

1. **Constant-stepsize Markovian stochastic approximation trajectories**
   (`namespace ProbabilityTheory`):
   - `ProbabilityTheory.markovianSAIterate`: trajectory
     $\theta_{t+1} = \theta_t + \alpha(f(\theta_t, \zeta_t) - \theta_t)$ driven by a noise
     sequence $\zeta : \mathbb{N} \to Z$.
   - `ProbabilityTheory.exists_markovianSAIterate_prefix_fn`: measurability/prefix factorization
     showing $\theta_s$ depends solely on the finite prefix $(\zeta_0, \dots, \zeta_{s-1})$.
2. **Finite-state time-homogeneous Markov chains** (`namespace ProbabilityTheory`):
   - `ProbabilityTheory.IsFiniteMarkovChain`: cylinder-event transition law on $(\Omega, \mu)$
     with transition matrix $P_Z$.
   - `ProbabilityTheory.IsFiniteMarkovChain.integrable_prefix`: Bochner integrability of any
     real-valued functional of a finite prefix $(\zeta_0, \dots, \zeta_{n-1})$.
   - `ProbabilityTheory.IsFiniteMarkovChain.integral_prefix_future_eq`: $k$-step conditional
     expectation identity
     $\mathbb{E}[g(\zeta_{0..s}, \zeta_{s+k})] =
     \mathbb{E}[\sum_{z'} (P_Z^k)(\zeta_s, z')\, g(\zeta_{0..s}, z')]$.
   - `ProbabilityTheory.exists_isFiniteMarkovChain`: canonical cylinder-space realization for any
     row-stochastic matrix $P_Z$ and initial probability distribution $\mu_0$ via Ionescu–Tulcea.

## Main declarations

* `ProbabilityTheory.markovianSAIterate`
* `ProbabilityTheory.markovianSAIterate_zero`
* `ProbabilityTheory.markovianSAIterate_succ`
* `ProbabilityTheory.exists_markovianSAIterate_prefix_fn`
* `ProbabilityTheory.IsFiniteMarkovChain`
* `ProbabilityTheory.isFiniteMarkovChain_def`
* `ProbabilityTheory.isFiniteMarkovChain_iff`
* `ProbabilityTheory.IsFiniteMarkovChain.integrable_prefix`
* `ProbabilityTheory.IsFiniteMarkovChain.integral_prefix_future_eq`
* `ProbabilityTheory.exists_isFiniteMarkovChain`

## Source correspondence

References:
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Section 1.1.
* Z. Chen, S. T. Maguluri, S. Shakkottai, and K. Shanmugam, "A Lyapunov theory for finite-sample
  guarantees of Markovian stochastic approximation," *Operations Research* 72(4), 1352–1367, 2024.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open Finset MeasureTheory

namespace ProbabilityTheory

section MarkovChainSA

universe u

/-- Constant-stepsize Markovian stochastic approximation trajectory
$\theta_{t+1} = \theta_t + \alpha(f(\theta_t, \zeta_t) - \theta_t)$ driven by a noise path
$\zeta : \mathbb{N} \to Z$. -/
def markovianSAIterate {ι Z : Type*} (f : (ι → ℝ) → Z → (ι → ℝ)) (α : ℝ)
    (θ₀ : ι → ℝ) (ζ : ℕ → Z) : ℕ → (ι → ℝ)
  | 0 => θ₀
  | t + 1 =>
      let θ := markovianSAIterate f α θ₀ ζ t
      θ + α • (f θ (ζ t) - θ)

/-- Initial iterate $\theta_0$ of `markovianSAIterate`. -/
@[simp, grind =]
theorem markovianSAIterate_zero {ι Z : Type*} (f : (ι → ℝ) → Z → (ι → ℝ)) (α : ℝ)
    (θ₀ : ι → ℝ) (ζ : ℕ → Z) :
    markovianSAIterate f α θ₀ ζ 0 = θ₀ := by
  rw [markovianSAIterate]

/-- One-step recursion for `markovianSAIterate`. -/
@[simp, grind =]
theorem markovianSAIterate_succ {ι Z : Type*} (f : (ι → ℝ) → Z → (ι → ℝ)) (α : ℝ)
    (θ₀ : ι → ℝ) (ζ : ℕ → Z) (t : ℕ) :
    markovianSAIterate f α θ₀ ζ (t + 1) =
      markovianSAIterate f α θ₀ ζ t +
        α • (f (markovianSAIterate f α θ₀ ζ t) (ζ t) - markovianSAIterate f α θ₀ ζ t) := by
  rw [markovianSAIterate]

private def markovianSAPrefix {ι Z : Type*} (f : (ι → ℝ) → Z → (ι → ℝ)) (α : ℝ)
    (θ₀ : ι → ℝ) : ∀ s : ℕ, (Fin s → Z) → (ι → ℝ)
  | 0, _ => θ₀
  | s + 1, hist =>
      let θ := markovianSAPrefix f α θ₀ s (fun i ↦ hist i.castSucc)
      θ + α • (f θ (hist (Fin.last s)) - θ)

private lemma markovianSAIterate_eq_prefix {ι Z : Type*} (f : (ι → ℝ) → Z → (ι → ℝ)) (α : ℝ)
    (θ₀ : ι → ℝ) (ζ : ℕ → Z) (s : ℕ) :
    markovianSAIterate f α θ₀ ζ s = markovianSAPrefix f α θ₀ s (fun i : Fin s ↦ ζ i.val) := by
  induction s with
  | zero => rw [markovianSAIterate_zero]; rfl
  | succ s ih =>
    simp only [markovianSAIterate_succ, markovianSAPrefix, Fin.val_castSucc, Fin.val_last, ih]

/-- Prefix dependence of `markovianSAIterate`: at step $s$, the iterate depends solely on the
finite noise prefix $(\zeta_0, \dots, \zeta_{s-1})$. -/
theorem exists_markovianSAIterate_prefix_fn {ι Z : Type*} (f : (ι → ℝ) → Z → (ι → ℝ)) (α : ℝ)
    (θ₀ : ι → ℝ) (s : ℕ) :
    ∃ H : (Fin s → Z) → (ι → ℝ),
      ∀ ζ : ℕ → Z, markovianSAIterate f α θ₀ ζ s = H (fun i : Fin s ↦ ζ i.val) :=
  ⟨markovianSAPrefix f α θ₀ s, fun ζ ↦ markovianSAIterate_eq_prefix f α θ₀ ζ s⟩

/-- Predicate asserting that $\zeta : \mathbb{N} \to \Omega \to Z$ is a discrete-time
time-homogeneous Markov chain on $(\Omega, \mu)$ with finite state space $Z$ and transition
matrix $P_Z$. -/
def IsFiniteMarkovChain {Ω Z : Type*} [MeasurableSpace Ω]
    (P_Z : Matrix Z Z ℝ) (μ : Measure Ω) (ζ : ℕ → Ω → Z) : Prop :=
  (∀ (t : ℕ) (z : Z), MeasurableSet {ω | ζ t ω = z}) ∧
    ∀ (t : ℕ) (hist : Fin (t + 1) → Z) (z' : Z),
      (μ {ω | (∀ i : Fin (t + 1), ζ i.val ω = hist i) ∧ ζ (t + 1) ω = z'}).toReal =
        (μ {ω | ∀ i : Fin (t + 1), ζ i.val ω = hist i}).toReal * P_Z (hist (Fin.last t)) z'

/-- Definitional formula for `IsFiniteMarkovChain`. -/
theorem isFiniteMarkovChain_def {Ω Z : Type*} [MeasurableSpace Ω]
    (P_Z : Matrix Z Z ℝ) (μ : Measure Ω) (ζ : ℕ → Ω → Z) :
    IsFiniteMarkovChain P_Z μ ζ =
      ((∀ (t : ℕ) (z : Z), MeasurableSet {ω | ζ t ω = z}) ∧
        ∀ (t : ℕ) (hist : Fin (t + 1) → Z) (z' : Z),
          (μ {ω | (∀ i : Fin (t + 1), ζ i.val ω = hist i) ∧ ζ (t + 1) ω = z'}).toReal =
            (μ {ω | ∀ i : Fin (t + 1), ζ i.val ω = hist i}).toReal *
              P_Z (hist (Fin.last t)) z') := by
  rw [IsFiniteMarkovChain]

/-- Characterization of `IsFiniteMarkovChain`. -/
@[simp, grind =]
theorem isFiniteMarkovChain_iff {Ω Z : Type*} [MeasurableSpace Ω]
    (P_Z : Matrix Z Z ℝ) (μ : Measure Ω) (ζ : ℕ → Ω → Z) :
    IsFiniteMarkovChain P_Z μ ζ ↔
      (∀ (t : ℕ) (z : Z), MeasurableSet {ω | ζ t ω = z}) ∧
        ∀ (t : ℕ) (hist : Fin (t + 1) → Z) (z' : Z),
          (μ {ω | (∀ i : Fin (t + 1), ζ i.val ω = hist i) ∧ ζ (t + 1) ω = z'}).toReal =
            (μ {ω | ∀ i : Fin (t + 1), ζ i.val ω = hist i}).toReal *
              P_Z (hist (Fin.last t)) z' := by
  rw [isFiniteMarkovChain_def]

private def cylEvent {Ω Z : Type*} (ζ : ℕ → Ω → Z) (n : ℕ) (hist : Fin n → Z) : Set Ω :=
  {ω | ∀ i : Fin n, ζ i.val ω = hist i}

private lemma measurableSet_cylEvent {Ω Z : Type*} [MeasurableSpace Ω] {ζ : ℕ → Ω → Z}
    (hmeas : ∀ t z, MeasurableSet {ω | ζ t ω = z}) (n : ℕ) (hist : Fin n → Z) :
    MeasurableSet (cylEvent ζ n hist) := by
  have heq : cylEvent ζ n hist = ⋂ i : Fin n, {ω | ζ i.val ω = hist i} := by
    ext ω; simp [cylEvent]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ hmeas i.val (hist i)

private lemma fn_prefix_eq_sum_indicator {Ω Z : Type*} [Fintype Z] (ζ : ℕ → Ω → Z)
    (n : ℕ) (H : (Fin n → Z) → ℝ) (ω : Ω) :
    H (fun i : Fin n ↦ ζ i.val ω) =
      ∑ hist : Fin n → Z, (cylEvent ζ n hist).indicator (fun _ ↦ H hist) ω := by
  classical
  rw [sum_eq_single (fun i : Fin n ↦ ζ i.val ω)]
  · have hmem : ω ∈ cylEvent ζ n (fun i : Fin n ↦ ζ i.val ω) := fun _ ↦ rfl
    simp [Set.indicator_of_mem hmem]
  · intro hist _ hne
    have hnot : ω ∉ cylEvent ζ n hist := fun h ↦ hne (funext h).symm
    simp [Set.indicator_of_notMem hnot]
  · intro habs; exact absurd (mem_univ _) habs

private lemma integrable_and_integral_finset_sum {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset α) {F : α → Ω → ℝ} (hF : ∀ a ∈ s, Integrable (F a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, F a ω) μ ∧
      ∫ ω, (∑ a ∈ s, F a ω) ∂μ = ∑ a ∈ s, ∫ ω, F a ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hint_s, hint_eq⟩ := ih fun b hb ↦ hF b (mem_insert_of_mem hb)
    have hint_a := hF a (mem_insert_self a s)
    simp_rw [sum_insert ha]
    exact ⟨hint_a.add hint_s, by rw [integral_add hint_a hint_s, hint_eq]⟩

private lemma integrable_fin_prefix {Ω Z : Type*} [MeasurableSpace Ω] [Finite Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ζ : ℕ → Ω → Z}
    (hmeas : ∀ t z, MeasurableSet {ω | ζ t ω = z}) (n : ℕ) (H : (Fin n → Z) → ℝ) :
    Integrable (fun ω ↦ H (fun i : Fin n ↦ ζ i.val ω)) μ := by
  cases nonempty_fintype Z
  have heq : (fun ω ↦ H (fun i : Fin n ↦ ζ i.val ω)) =
      fun ω ↦ ∑ hist : Fin n → Z, (cylEvent ζ n hist).indicator (fun _ ↦ H hist) ω :=
    funext (fn_prefix_eq_sum_indicator ζ n H)
  rw [heq]
  exact (integrable_and_integral_finset_sum univ fun hist _ ↦
    (integrable_const (H hist)).indicator (measurableSet_cylEvent hmeas n hist)).1

/-- Bochner integrability of any real-valued functional of a finite prefix
$(\zeta_0, \dots, \zeta_{n-1})$ of a finite-state Markov chain. -/
theorem IsFiniteMarkovChain.integrable_prefix
    {Ω Z : Type*} [MeasurableSpace Ω] [Finite Z]
    {P_Z : Matrix Z Z ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ζ : ℕ → Ω → Z} (hchain : IsFiniteMarkovChain P_Z μ ζ)
    (n : ℕ) (H : (Fin n → Z) → ℝ) :
    Integrable (fun ω ↦ H (fun i : Fin n ↦ ζ i.val ω)) μ :=
  integrable_fin_prefix hchain.1 n H

private lemma integral_fin_prefix_eq_sum {Ω Z : Type*} [MeasurableSpace Ω] [Fintype Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ζ : ℕ → Ω → Z}
    (hmeas : ∀ t z, MeasurableSet {ω | ζ t ω = z}) (n : ℕ) (H : (Fin n → Z) → ℝ) :
    ∫ ω, H (fun i : Fin n ↦ ζ i.val ω) ∂μ =
      ∑ hist : Fin n → Z, (μ (cylEvent ζ n hist)).toReal * H hist := by
  have heq : (fun ω ↦ H (fun i : Fin n ↦ ζ i.val ω)) =
      fun ω ↦ ∑ hist : Fin n → Z, (cylEvent ζ n hist).indicator (fun _ ↦ H hist) ω :=
    funext (fn_prefix_eq_sum_indicator ζ n H)
  rw [heq, (integrable_and_integral_finset_sum univ fun hist _ ↦
    (integrable_const (H hist)).indicator (measurableSet_cylEvent hmeas n hist)).2]
  refine sum_congr rfl fun hist _ ↦ ?_
  rw [integral_indicator (measurableSet_cylEvent hmeas n hist), setIntegral_const,
    Measure.real, smul_eq_mul]

private lemma integral_prefix_one_step_eq {Ω Z : Type*} [MeasurableSpace Ω] [Fintype Z]
    {P_Z : Matrix Z Z ℝ} {μ : Measure Ω} [IsFiniteMeasure μ] {ζ : ℕ → Ω → Z}
    (hchain : IsFiniteMarkovChain P_Z μ ζ) (s : ℕ) (g : (Fin (s + 1) → Z) → Z → ℝ) :
    ∫ ω, g (fun i ↦ ζ i.val ω) (ζ (s + 1) ω) ∂μ =
      ∫ ω, (∑ z' : Z, P_Z (ζ s ω) z' * g (fun i ↦ ζ i.val ω) z') ∂μ := by
  let H₂ : (Fin (s + 2) → Z) → ℝ :=
    fun full ↦ g (fun i : Fin (s + 1) ↦ full i.castSucc) (full (Fin.last (s + 1)))
  let H₁ : (Fin (s + 1) → Z) → ℝ :=
    fun hist ↦ ∑ z' : Z, P_Z (hist (Fin.last s)) z' * g hist z'
  have hL : ∫ ω, g (fun i ↦ ζ i.val ω) (ζ (s + 1) ω) ∂μ =
      ∫ ω, H₂ (fun j : Fin (s + 2) ↦ ζ j.val ω) ∂μ := rfl
  have hR : ∫ ω, (∑ z' : Z, P_Z (ζ s ω) z' * g (fun i ↦ ζ i.val ω) z') ∂μ =
      ∫ ω, H₁ (fun i : Fin (s + 1) ↦ ζ i.val ω) ∂μ := rfl
  rw [hL, hR, integral_fin_prefix_eq_sum hchain.1 (s + 2) H₂,
    integral_fin_prefix_eq_sum hchain.1 (s + 1) H₁]
  rw [← (Fin.snocEquiv fun _ : Fin (s + 2) ↦ Z).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun hist _ ↦ ?_
  dsimp [H₁]
  rw [mul_sum]
  refine sum_congr rfl fun z' _ ↦ ?_
  dsimp [H₂]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hcyl : cylEvent ζ (s + 2) (Fin.snoc hist z') =
      {ω | (∀ i : Fin (s + 1), ζ i.val ω = hist i) ∧ ζ (s + 1) ω = z'} := by
    ext ω
    simp only [cylEvent, Set.mem_ofPred_eq, Fin.forall_fin_succ', Fin.val_castSucc,
      Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
  rw [hcyl, hchain.2 s hist z']
  change (μ (cylEvent ζ (s + 1) hist)).toReal * P_Z (hist (Fin.last s)) z' *
    g (fun i ↦ hist i) z' = _
  ring

/-- Multi-step conditional expectation identity for a finite-state Markov chain: for any
$s, k \in \mathbb{N}$ and observable $g : Z^{s+1} \times Z \to \mathbb{R}$,
$\mathbb{E}[g(\zeta_{0..s}, \zeta_{s+k})] =
\mathbb{E}[\sum_{z'} (P_Z^k)(\zeta_s, z')\, g(\zeta_{0..s}, z')]$. -/
theorem IsFiniteMarkovChain.integral_prefix_future_eq
    {Ω Z : Type*} [MeasurableSpace Ω] [Fintype Z] [DecidableEq Z]
    {P_Z : Matrix Z Z ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ζ : ℕ → Ω → Z} (hchain : IsFiniteMarkovChain P_Z μ ζ)
    (s k : ℕ) (g : (Fin (s + 1) → Z) → Z → ℝ) :
    ∫ ω, g (fun i ↦ ζ i.val ω) (ζ (s + k) ω) ∂μ =
      ∫ ω, (∑ z' : Z, (P_Z ^ k) (ζ s ω) z' * g (fun i ↦ ζ i.val ω) z') ∂μ := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.add_zero, pow_zero, Matrix.one_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp
  | succ k ih =>
    have hshift : s + (k + 1) = (s + 1) + k := by omega
    simp_rw [hshift]
    let g' : (Fin (s + 2) → Z) → Z → ℝ :=
      fun full z' ↦ g (fun i : Fin (s + 1) ↦ full i.castSucc) z'
    have h1 : ∫ ω, g (fun i ↦ ζ i.val ω) (ζ ((s + 1) + k) ω) ∂μ =
        ∫ ω, g' (fun j : Fin (s + 2) ↦ ζ j.val ω) (ζ ((s + 1) + k) ω) ∂μ := rfl
    rw [h1, ih (s + 1) g']
    let g₁ : (Fin (s + 1) → Z) → Z → ℝ :=
      fun hist y ↦ ∑ z' : Z, (P_Z ^ k) y z' * g hist z'
    have h2 : ∫ ω, (∑ z' : Z, (P_Z ^ k) (ζ (s + 1) ω) z' *
          g' (fun j : Fin (s + 2) ↦ ζ j.val ω) z') ∂μ =
        ∫ ω, g₁ (fun i : Fin (s + 1) ↦ ζ i.val ω) (ζ (s + 1) ω) ∂μ := rfl
    rw [h2, integral_prefix_one_step_eq hchain s g₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [g₁]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z' _ ↦ ?_
    rw [pow_succ', Matrix.mul_apply, sum_mul]
    exact sum_congr rfl fun y _ ↦ by ring

private def DiscState (Z : Type u) : Type u := Z

private instance instFintypeDiscState {Z : Type u} [Fintype Z] : Fintype (DiscState Z) :=
  ‹Fintype Z›

private instance instMeasurableSpaceDiscState (Z : Type u) : MeasurableSpace (DiscState Z) := ⊤

private instance instMeasurableSingletonClassDiscState (Z : Type u) :
    MeasurableSingletonClass (DiscState Z) :=
  ⟨fun _ ↦ trivial⟩

/-- Canonical cylinder-space realization: for every finite row-stochastic matrix $P_Z$ and
initial probability distribution $\mu_0$ on $Z$, there exists a probability space $(\Omega, \mu)$
and a coordinate process $\zeta : \mathbb{N} \to \Omega \to Z$ satisfying
`IsFiniteMarkovChain P_Z μ ζ` with initial marginal $\mu_0$. -/
theorem exists_isFiniteMarkovChain {Z : Type u} [Fintype Z]
    {P_Z : Matrix Z Z ℝ} (hP : IsStochasticMatrix P_Z) {μ₀ : Z → ℝ} (hμ₀ : IsProbDist μ₀) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (ζ : ℕ → Ω → Z),
      @IsProbabilityMeasure Ω mΩ μ ∧
      @IsFiniteMarkovChain Ω Z mΩ P_Z μ ζ ∧
      ∀ z : Z, (μ {ω | ζ 0 ω = z}).toReal = μ₀ z := by
  classical
  let P' : Matrix (DiscState Z) (DiscState Z) ℝ := P_Z
  have hP' : IsStochasticMatrix P' := hP
  let μ₀' : DiscState Z → ℝ := μ₀
  have hμ₀' : IsProbDist μ₀' := hμ₀
  let κ : Kernel (DiscState Z) (DiscState Z) :=
    Matrix.rowStochastic.toKernel hP'.toRowStochastic
  let ν₀ : Measure (DiscState Z) := hμ₀'.toPMF.toMeasure
  let μ : Measure (ℕ → DiscState Z) := TauCeti.Probability.markovChainLaw ν₀ κ
  let ζ : ℕ → (ℕ → DiscState Z) → Z := fun t ω ↦ ω t
  have hν₀_apply (z : DiscState Z) : (ν₀ {z}).toReal = μ₀ z := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ₀.nonneg z)]
  have hκ_apply (a b : DiscState Z) : (κ a {b}).toReal = P_Z a b := by
    rw [Matrix.rowStochastic.toKernel_apply_singleton hP'.toRowStochastic a b,
      ENNReal.coe_toReal, IsStochasticMatrix.coe_toRowStochastic_apply hP' a b]
  have hprefix (n : ℕ) (w : Fin (n + 1) → Z) :
      (μ (cylEvent ζ (n + 1) w)).toReal =
        μ₀ (w 0) * ∏ i : Fin n, P_Z (w i.castSucc) (w i.succ) := by
    let w' : Fin (n + 1) → DiscState Z := w
    have hpre : cylEvent ζ (n + 1) w =
        (fun (ω : ℕ → DiscState Z) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' {w'} := by
      ext ω
      simp only [cylEvent, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
    have hmap := TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton ν₀ κ n w'
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton w')] at hmap
    rw [hpre, hmap, ENNReal.toReal_mul, hν₀_apply (w' 0), ENNReal.toReal_prod]
    congr 1
    exact prod_congr rfl fun i _ ↦ hκ_apply (w' i.castSucc) (w' i.succ)
  refine ⟨ℕ → DiscState Z, inferInstance, μ, ζ, inferInstance, ⟨?_, ?_⟩, ?_⟩
  · intro t z
    have hmeas : Measurable (fun ω : ℕ → DiscState Z ↦ ω t) := measurable_pi_apply t
    have hsing : MeasurableSet ({z} : Set (DiscState Z)) :=
      @measurableSet_singleton (DiscState Z) (instMeasurableSpaceDiscState Z)
        (instMeasurableSingletonClassDiscState Z) z
    exact hmeas hsing
  · intro t hist z'
    have hcyl : {ω : ℕ → DiscState Z |
          (∀ i : Fin (t + 1), ζ i.val ω = hist i) ∧ ζ (t + 1) ω = z'} =
        cylEvent ζ (t + 2) (Fin.snoc hist z') := by
      ext ω
      simp only [cylEvent, Set.mem_ofPred_eq, Fin.forall_fin_succ', Fin.val_castSucc,
        Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
    rw [hcyl, hprefix (t + 1) (Fin.snoc hist z')]
    have h0 : Fin.snoc (α := fun _ : Fin (t + 2) ↦ Z) hist z' 0 = hist 0 := by
      simp
    rw [h0, Fin.prod_univ_castSucc]
    have hprod_init : (∏ i : Fin t,
          P_Z (Fin.snoc (α := fun _ : Fin (t + 2) ↦ Z) hist z' i.castSucc.castSucc)
            (Fin.snoc (α := fun _ : Fin (t + 2) ↦ Z) hist z' i.castSucc.succ)) =
        ∏ i : Fin t, P_Z (hist i.castSucc) (hist i.succ) := by
      refine prod_congr rfl fun i _ ↦ ?_
      rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
    have hlast : P_Z (Fin.snoc (α := fun _ : Fin (t + 2) ↦ Z) hist z' (Fin.last t).castSucc)
          (Fin.snoc (α := fun _ : Fin (t + 2) ↦ Z) hist z' (Fin.last t).succ) =
        P_Z (hist (Fin.last t)) z' := by
      rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    rw [hprod_init, hlast, ← mul_assoc]
    congr 1
    exact (hprefix t hist).symm
  · intro z
    have hcyl0 : {ω : ℕ → DiscState Z | ζ 0 ω = z} = cylEvent ζ 1 (fun _ ↦ z) := by
      ext ω; simp [cylEvent]
    rw [hcyl0, hprefix 0 (fun _ ↦ z)]
    simp

end MarkovChainSA

end ProbabilityTheory
