module

public import PaperLib.Probability.Control.FiniteHorizonMDP.Selection
public import Mathlib.Probability.Kernel.Composition.Prod

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral

/-!
# Finite-Horizon Controlled MDPs and Ionescu–Tulcea Trajectory Measures

This module defines finite-horizon controlled Markov decision processes (MDPs) over general
measurable state spaces and topological action spaces, together with deterministic Markov policies,
mixed Markov policies, and history-dependent randomized (causal) policies, and constructs their
finite-horizon Ionescu–Tulcea trajectory measures and expected cumulative and terminal costs.

## Main declarations

- `ProbabilityTheory.KernelMDP`, `ProbabilityTheory.KernelMDP.tail`,
  `ProbabilityTheory.KernelMDP.withCosts`.
- `ProbabilityTheory.DetMarkovPolicy`, `ProbabilityTheory.DetMarkovPolicy.tail`,
  `ProbabilityTheory.DetMarkovPolicy.cons`, `ProbabilityTheory.DetMarkovPolicy.const`.
- `ProbabilityTheory.CausalPolicy`, `ProbabilityTheory.CausalPolicy.ofMarkov`,
  `ProbabilityTheory.CausalPolicy.tail`.
- `ProbabilityTheory.trajKernel`, `ProbabilityTheory.trajKernel_zero`,
  `ProbabilityTheory.trajKernel_succ`, `ProbabilityTheory.integral_trajKernel_succ`,
  `ProbabilityTheory.expectedTrajCost`, `ProbabilityTheory.expectedTrajCost_zero`,
  `ProbabilityTheory.expectedTrajCost_succ`, `ProbabilityTheory.expectedTrajTerminal`,
  `ProbabilityTheory.expectedTrajTerminal_zero`, `ProbabilityTheory.expectedTrajTerminal_succ`.
- `ProbabilityTheory.trajMeasurableSpace`, `ProbabilityTheory.measurable_trajKernel_apply`,
  `ProbabilityTheory.measurable_trajKernel`, `ProbabilityTheory.MixedPolicy`,
  `ProbabilityTheory.MixedPolicy.pure`, `ProbabilityTheory.MixedPolicy.mix`,
  `ProbabilityTheory.mixedTrajMeasure`, `ProbabilityTheory.mixedTrajMeasure_apply`,
  `ProbabilityTheory.mixedTrajMeasure_pure`, `ProbabilityTheory.mixedTrajMeasure_mix`,
  `ProbabilityTheory.expectedMixedCost`, `ProbabilityTheory.expectedMixedCost_pure`,
  `ProbabilityTheory.expectedMixedCost_eq_integral`, `ProbabilityTheory.expectedMixedCost_mix`,
  `ProbabilityTheory.expectedMixedTerminal`, `ProbabilityTheory.expectedMixedTerminal_pure`,
  `ProbabilityTheory.expectedMixedTerminal_eq_integral`,
  `ProbabilityTheory.expectedMixedTerminal_mix`.
- `ProbabilityTheory.causalTrajKernel`, `ProbabilityTheory.causalTrajKernel_zero`,
  `ProbabilityTheory.causalTrajKernel_ofMarkov`, `ProbabilityTheory.expectedCausalCost`,
  `ProbabilityTheory.expectedCausalCost_ofMarkov`, `ProbabilityTheory.expectedCausalTerminal`,
  `ProbabilityTheory.expectedCausalTerminal_ofMarkov`.
-/

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace ProbabilityTheory

lemma measurable_finCons {Z α : Type*} [MeasurableSpace Z] [MeasurableSpace α] {n : ℕ}
    {g : Z → α} (hg : Measurable g) {f : Z → (Fin n → α)} (hf : Measurable f) :
    Measurable fun z ↦ Fin.cons (α := fun _ ↦ α) (g z) (f z) := by
  rw [measurable_pi_iff]
  refine Fin.cases ?_ fun i ↦ ?_
  · simp only [Fin.cons_zero]; exact hg
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp hf

lemma measurable_snoc {Z α : Type*} [MeasurableSpace Z] [MeasurableSpace α] {n : ℕ}
    {f : Z → (Fin n → α)} (hf : Measurable f) {g : Z → α} (hg : Measurable g) :
    Measurable fun z ↦ Fin.snoc (α := fun _ ↦ α) (f z) (g z) := by
  rw [measurable_pi_iff]
  refine Fin.lastCases ?_ fun i ↦ ?_
  · simp only [Fin.snoc_last]; exact hg
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp hf

private lemma integral_bind_kernel {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α)
    (κ : Kernel α β) {f : β → E} (hf : Integrable f (μ.bind κ)) :
    ∫ y, f y ∂(μ.bind κ) = ∫ x, (∫ y, f y ∂(κ x)) ∂μ := by
  have h_eq : (κ ∘ₖ Kernel.const Unit μ) () = μ.bind κ := by
    rw [Kernel.comp_apply, Kernel.const_apply]
  have h := Kernel.integral_comp (κ := Kernel.const Unit μ) (η := κ) (a := ()) (h_eq ▸ hf)
  rwa [h_eq, Kernel.const_apply] at h

private lemma integrable_bind_kernel {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α)
    (κ : Kernel α β) {f : β → E} (hf : Integrable f (μ.bind κ)) :
    Integrable (fun x ↦ ∫ y, f y ∂(κ x)) μ := by
  have h_eq : (κ ∘ₖ Kernel.const Unit μ) () = μ.bind κ := by
    rw [Kernel.comp_apply, Kernel.const_apply]
  simpa [Kernel.const_apply] using (h_eq ▸ hf).integral_comp

/-- Any measurable real-valued function uniformly bounded on a finite measure space is Bochner
integrable. -/
lemma integrable_of_bounded_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ ω, |f ω| ≤ C) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf_bdd
  exact Integrable.of_bound hf_meas.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)

/-- The absolute value of the Bochner integral against a probability measure is bounded by
`max C 0` whenever `|f ω| ≤ C` everywhere. -/
lemma abs_integral_le_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ} (hf_bdd : ∀ ω, |f ω| ≤ C) :
    |∫ ω, f ω ∂μ| ≤ max C 0 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ := μ) (C := max C 0)
    (Filter.Eventually.of_forall fun ω ↦ ?_)).trans (by simp)
  rw [Real.norm_eq_abs]; exact (hf_bdd ω).trans (le_max_left _ _)

private lemma integral_mix_measure {Ω : Type*} [MeasurableSpace Ω] (μ₁ μ₂ : Measure Ω)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Ω → ℝ}
    (hf1 : Integrable f μ₁) (hf2 : Integrable f μ₂) :
    ∫ ω, f ω ∂(ENNReal.ofReal p • μ₁ + ENNReal.ofReal (1 - p) • μ₂) =
      p * ∫ ω, f ω ∂μ₁ + (1 - p) * ∫ ω, f ω ∂μ₂ := by
  rw [integral_add_measure (hf1.smul_measure ENNReal.ofReal_ne_top)
    (hf2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), smul_eq_mul, smul_eq_mul]

/-- Composition-product of two kernels retaining the intermediate state. -/
noncomputable def kernelBindProd {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (κ : Kernel α β) (η : Kernel (α × β) γ) :
    Kernel α ((α × β) × γ) :=
  (Kernel.id ×ₖ η) ∘ₖ (Kernel.id ×ₖ κ)

lemma isMarkovKernel_kernelBindProd {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (κ : Kernel α β) (η : Kernel (α × β) γ)
    (hκ : IsMarkovKernel κ) (hη : IsMarkovKernel η) : IsMarkovKernel (kernelBindProd κ η) := by
  rw [kernelBindProd]; infer_instance

private lemma isMarkovKernel_comp_id_prod {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {κ : Kernel α β} {η : Kernel β γ}
    (hκ : IsMarkovKernel κ) (hη : IsMarkovKernel η) :
    IsMarkovKernel ((Kernel.id ×ₖ η) ∘ₖ κ) := by infer_instance

private lemma isMarkovKernel_map_comp_id_prod {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {κ : Kernel α β} {η : Kernel β γ} (hκ : IsMarkovKernel κ) (hη : IsMarkovKernel η)
    {f : β × γ → δ} (hf : Measurable f) :
    IsMarkovKernel (((Kernel.id ×ₖ η) ∘ₖ κ).map f) := by
  have _ := isMarkovKernel_comp_id_prod hκ hη; exact Kernel.IsMarkovKernel.map _ hf

private lemma integral_kernelBindProd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) [IsMarkovKernel κ]
    (η : Kernel (α × β) γ) [IsMarkovKernel η] (a : α)
    {F : (α × β) × γ → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ q, |F q| ≤ C) :
    ∫ q, F q ∂(kernelBindProd κ η a) = ∫ b, (∫ c, F ((a, b), c) ∂(η (a, b))) ∂(κ a) := by
  obtain ⟨C, hC⟩ := hF_bdd
  have hF_int : Integrable F (((Kernel.id ×ₖ η) ∘ₖ (Kernel.id ×ₖ κ)) a) :=
    integrable_of_bounded_measurable _ hF_meas ⟨C, hC⟩
  rw [kernelBindProd, Kernel.integral_comp hF_int]
  have h_mid : ∀ p : α × β, (∫ q, F q ∂((Kernel.id ×ₖ η) p)) = ∫ c, F (p, c) ∂(η p) := fun p ↦ by
    rw [Kernel.prod_apply, Kernel.id_apply,
      MeasureTheory.integral_prod F (integrable_of_bounded_measurable _ hF_meas ⟨C, hC⟩)]
    exact integral_dirac' (fun p' ↦ ∫ c, F (p', c) ∂(η p)) p
      (hF_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.const (α × β) (η p)))
  simp_rw [h_mid]
  let G : α × β → ℝ := fun p ↦ ∫ c, F (p, c) ∂(η p)
  have hG_meas : Measurable G := by
    have h_eq : G = fun p ↦ ∫ q, F q ∂((Kernel.id ×ₖ η) p) := funext fun p ↦ (h_mid p).symm
    rw [h_eq]; exact (hF_meas.stronglyMeasurable.integral_kernel).measurable
  have hG_int : Integrable G ((Kernel.id ×ₖ κ) a) := integrable_of_bounded_measurable _ hG_meas
    ⟨max C 0, fun p ↦ abs_integral_le_of_bounded _ fun c ↦ hC (p, c)⟩
  rw [Kernel.prod_apply, Kernel.id_apply] at hG_int ⊢
  rw [MeasureTheory.integral_prod G hG_int]
  exact integral_dirac' (fun a' ↦ ∫ b, G (a', b) ∂(κ a)) a
    (hG_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.const α (κ a)))

/-! ### Controlled MDP and Policy Structures -/

section ModelsAndPolicies

/-- A finite-horizon controlled Markov decision process with measurable state space $X$,
measurable action space $U$, horizon $N$, transition kernel $T : X \times U \to \mathcal{P}(X)$,
stage costs $\ell_k : X \times U \to \mathbb{R}$, and terminal cost $g : X \to \mathbb{R}$. -/
@[ext]
structure KernelMDP (X U : Type*) [MeasurableSpace X] [MeasurableSpace U] (N : ℕ) where
  /-- One-step controlled transition kernel $T(\cdot \mid x, u)$. -/
  kernel : Kernel (X × U) X
  isMarkovKernel : IsMarkovKernel kernel
  /-- Stage cost $\ell_k(x, u)$ incurred at step $k \in \mathrm{Fin}\,N$. -/
  stageCost : Fin N → X → U → ℝ
  /-- Terminal cost $g(x)$ incurred at final time $N$. -/
  terminalCost : X → ℝ
  measurable_stageCost : ∀ k u, Measurable fun x ↦ stageCost k x u
  measurable_terminalCost : Measurable terminalCost

attribute [instance] KernelMDP.isMarkovKernel

/-- A deterministic Markov policy $\pi = (\mu_0, \dots, \mu_{N-1})$ consisting of measurable
state-feedback decision rules $\mu_k : X \to U$. -/
@[ext]
structure DetMarkovPolicy (X U : Type*) [MeasurableSpace X] [MeasurableSpace U] (N : ℕ) where
  /-- Measurable feedback decision rule $\mu_k : X \to U$ at step $k$. -/
  act : Fin N → X → U
  measurable_act : ∀ k, Measurable (act k)

/-- A causal (history-dependent randomized) policy $\pi = (\pi_0, \dots, \pi_{N-1})$, where each
$\pi_k$ is a Markov kernel from the state history $(X_0, \dots, X_k) \in X^{k+1}$ to $U$. -/
@[ext]
structure CausalPolicy (X U : Type*) [MeasurableSpace X] [MeasurableSpace U] (N : ℕ) where
  /-- Randomized action kernel $\pi_k(\cdot \mid x_0, \dots, x_k)$ at step $k$. -/
  actKernel : ∀ k : Fin N, Kernel (Fin (k.val + 1) → X) U
  isMarkovKernel : ∀ k : Fin N, IsMarkovKernel (actKernel k)

attribute [instance] CausalPolicy.isMarkovKernel

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Tail sub-MDP obtained by dropping the initial stage $0$ of an $(N + 1)$-horizon MDP. -/
def KernelMDP.tail {N : ℕ} (M : KernelMDP X U (N + 1)) : KernelMDP X U N where
  kernel := M.kernel
  isMarkovKernel := M.isMarkovKernel
  stageCost := fun k ↦ M.stageCost k.succ
  terminalCost := M.terminalCost
  measurable_stageCost := fun k u ↦ M.measurable_stageCost k.succ u
  measurable_terminalCost := M.measurable_terminalCost

@[simp, grind =] lemma KernelMDP.tail_kernel {N : ℕ} (M : KernelMDP X U (N + 1)) :
    M.tail.kernel = M.kernel := rfl

@[simp, grind =] lemma KernelMDP.tail_stageCost {N : ℕ} (M : KernelMDP X U (N + 1))
    (k : Fin N) : M.tail.stageCost k = M.stageCost k.succ := rfl

@[simp, grind =] lemma KernelMDP.tail_terminalCost {N : ℕ}
    (M : KernelMDP X U (N + 1)) : M.tail.terminalCost = M.terminalCost := rfl

/-- Replace the stage and terminal costs of a finite-horizon MDP while preserving its kernel. -/
def KernelMDP.withCosts {N : ℕ} (M : KernelMDP X U N)
    (stageCost' : Fin N → X → U → ℝ) (terminalCost' : X → ℝ)
    (h_stage : ∀ k u, Measurable fun x ↦ stageCost' k x u)
    (h_term : Measurable terminalCost') : KernelMDP X U N where
  kernel := M.kernel
  isMarkovKernel := M.isMarkovKernel
  stageCost := stageCost'
  terminalCost := terminalCost'
  measurable_stageCost := h_stage
  measurable_terminalCost := h_term

@[simp, grind =] lemma KernelMDP.withCosts_kernel {N : ℕ} (M : KernelMDP X U N)
    (s' : Fin N → X → U → ℝ) (t' : X → ℝ) (hs : ∀ k u, Measurable fun x ↦ s' k x u)
    (ht : Measurable t') : (M.withCosts s' t' hs ht).kernel = M.kernel := rfl

@[simp, grind =] lemma KernelMDP.withCosts_stageCost {N : ℕ} (M : KernelMDP X U N)
    (s' : Fin N → X → U → ℝ) (t' : X → ℝ) (hs : ∀ k u, Measurable fun x ↦ s' k x u)
    (ht : Measurable t') : (M.withCosts s' t' hs ht).stageCost = s' := rfl

@[simp, grind =] lemma KernelMDP.withCosts_terminalCost {N : ℕ}
    (M : KernelMDP X U N) (s' : Fin N → X → U → ℝ) (t' : X → ℝ)
    (hs : ∀ k u, Measurable fun x ↦ s' k x u) (ht : Measurable t') :
    (M.withCosts s' t' hs ht).terminalCost = t' := rfl

/-- Tail Markov policy obtained by dropping the initial decision rule $\mu_0$. -/
def DetMarkovPolicy.tail {N : ℕ} (π : DetMarkovPolicy X U (N + 1)) : DetMarkovPolicy X U N where
  act := fun k ↦ π.act k.succ
  measurable_act := fun k ↦ π.measurable_act k.succ

@[simp, grind =] lemma DetMarkovPolicy.tail_act {N : ℕ} (π : DetMarkovPolicy X U (N + 1))
    (k : Fin N) : π.tail.act k = π.act k.succ := rfl

/-- Prepend a measurable decision rule $\mu_0 : X \to U$ to an $N$-step Markov policy. -/
def DetMarkovPolicy.cons {N : ℕ} (μ₀ : X → U) (hμ₀ : Measurable μ₀)
    (π : DetMarkovPolicy X U N) : DetMarkovPolicy X U (N + 1) where
  act := Fin.cases μ₀ π.act
  measurable_act := Fin.cases hμ₀ π.measurable_act

@[simp, grind =] lemma DetMarkovPolicy.cons_act_zero {N : ℕ} (μ₀ : X → U) (hμ₀ : Measurable μ₀)
    (π : DetMarkovPolicy X U N) : (DetMarkovPolicy.cons μ₀ hμ₀ π).act 0 = μ₀ := rfl

@[simp, grind =] lemma DetMarkovPolicy.cons_act_succ {N : ℕ} (μ₀ : X → U) (hμ₀ : Measurable μ₀)
    (π : DetMarkovPolicy X U N) (k : Fin N) :
    (DetMarkovPolicy.cons μ₀ hμ₀ π).act k.succ = π.act k := rfl

@[simp, grind =] lemma DetMarkovPolicy.tail_cons {N : ℕ} (μ₀ : X → U) (hμ₀ : Measurable μ₀)
    (π : DetMarkovPolicy X U N) : (DetMarkovPolicy.cons μ₀ hμ₀ π).tail = π := by ext k x; rfl

@[simp] lemma DetMarkovPolicy.cons_head_tail {N : ℕ} (π : DetMarkovPolicy X U (N + 1)) :
    DetMarkovPolicy.cons (π.act 0) (π.measurable_act 0) π.tail = π := by
  ext k x; cases k using Fin.cases <;> rfl

/-- Constant deterministic Markov policy selecting action $u \in U$ at every step and state. -/
def DetMarkovPolicy.const {N : ℕ} (u : U) : DetMarkovPolicy X U N where
  act := fun _ _ ↦ u
  measurable_act := fun _ ↦ measurable_const

@[simp, grind =] lemma DetMarkovPolicy.const_act {N : ℕ} (u : U) (k : Fin N) (x : X) :
    (DetMarkovPolicy.const (X := X) (N := N) u).act k x = u := rfl

/-- Embed a deterministic Markov policy into the class of causal policies via Dirac action
kernels concentrated on the current state $X_k$. -/
noncomputable def CausalPolicy.ofMarkov {N : ℕ} (π : DetMarkovPolicy X U N) :
    CausalPolicy X U N where
  actKernel := fun k ↦
    Kernel.deterministic (fun h : Fin (k.val + 1) → X ↦ π.act k (h (Fin.last k.val)))
      ((π.measurable_act k).comp (measurable_pi_apply (Fin.last k.val)))
  isMarkovKernel := fun _ ↦ inferInstance

@[simp, grind =] lemma CausalPolicy.ofMarkov_actKernel {N : ℕ} (π : DetMarkovPolicy X U N)
    (k : Fin N) (h : Fin (k.val + 1) → X) :
    (CausalPolicy.ofMarkov π).actKernel k h = Measure.dirac (π.act k (h (Fin.last k.val))) := by
  rw [CausalPolicy.ofMarkov, Kernel.deterministic_apply]

/-- Conditional tail causal policy obtained after observing initial state $x_0$. -/
noncomputable def CausalPolicy.tail {N : ℕ} (π : CausalPolicy X U (N + 1)) (x₀ : X) :
    CausalPolicy X U N where
  actKernel := fun k ↦ (π.actKernel k.succ).comap (Fin.cons (α := fun _ ↦ X) x₀)
    (measurable_finCons measurable_const measurable_id)
  isMarkovKernel := fun k ↦ have _ := π.isMarkovKernel k.succ; inferInstance

@[simp] lemma CausalPolicy.tail_ofMarkov {N : ℕ} (π : DetMarkovPolicy X U (N + 1)) (x₀ : X) :
    (CausalPolicy.ofMarkov π).tail x₀ = CausalPolicy.ofMarkov π.tail := by
  ext k h s hs
  rw [CausalPolicy.tail, Kernel.comap_apply, CausalPolicy.ofMarkov_actKernel,
    CausalPolicy.ofMarkov_actKernel]
  have h_last : Fin.cons (α := fun _ ↦ X) x₀ h (Fin.last k.succ.val) = h (Fin.last k.val) := by
    change Fin.cons (α := fun _ ↦ X) x₀ h (Fin.last (k.val + 1)) = h (Fin.last k.val)
    rw [← Fin.succ_last, Fin.cons_succ]
  rw [h_last]; rfl

end ModelsAndPolicies

/-! ### Trajectory Kernels, Mixed Policies, and Causal Trajectory Kernels -/

section TrajectoryMeasures

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Finite-horizon Ionescu–Tulcea trajectory kernel mapping an initial state $x_0 \in X$ to the
induced probability measure on $((X \times U)^N \times X)$ under a Markov policy $\pi$. -/
noncomputable def trajKernel (T : Kernel (X × U) X) [IsMarkovKernel T] :
    ∀ {N : ℕ}, DetMarkovPolicy X U N → Kernel X ((Fin N → X × U) × X)
  | 0, _ => Kernel.deterministic (fun x₀ : X ↦ ((Fin.elim0 : Fin 0 → X × U), x₀))
      (measurable_const.prodMk measurable_id)
  | _ + 1, π =>
      let step0 : Kernel X X :=
        T.comap (fun x₀ ↦ (x₀, π.act 0 x₀)) (measurable_id.prodMk (π.measurable_act 0))
      let rest : Kernel X ((Fin _ → X × U) × X) := trajKernel T π.tail ∘ₖ step0
      (Kernel.id ×ₖ rest).map
        (fun p ↦ (Fin.cons (α := fun _ ↦ X × U) (p.1, π.act 0 p.1) p.2.1, p.2.2))

instance isMarkovKernel_trajKernel (T : Kernel (X × U) X) [IsMarkovKernel T] :
    ∀ {N : ℕ} (π : DetMarkovPolicy X U N), IsMarkovKernel (trajKernel T π)
  | 0, _ => by rw [trajKernel]; infer_instance
  | _ + 1, π => by
      rw [trajKernel]; have _ := isMarkovKernel_trajKernel T π.tail
      exact Kernel.IsMarkovKernel.map _
        ((measurable_finCons (measurable_fst.prodMk ((π.measurable_act 0).comp measurable_fst))
          (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))

@[simp] theorem trajKernel_zero (T : Kernel (X × U) X) [IsMarkovKernel T]
    (π : DetMarkovPolicy X U 0) (x₀ : X) :
    trajKernel T π x₀ = Measure.dirac ((Fin.elim0 : Fin 0 → X × U), x₀) := by
  rw [trajKernel, Kernel.deterministic_apply]

theorem trajKernel_succ (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (π : DetMarkovPolicy X U (N + 1)) (x₀ : X) :
    trajKernel T π x₀ = ((T (x₀, π.act 0 x₀)).bind (trajKernel T π.tail)).map
      (fun ω' ↦ (Fin.cons (α := fun _ ↦ X × U) (x₀, π.act 0 x₀) ω'.1, ω'.2)) := by
  let step0 : Kernel X X :=
    T.comap (fun x ↦ (x, π.act 0 x)) (measurable_id.prodMk (π.measurable_act 0))
  let rest : Kernel X ((Fin N → X × U) × X) := trajKernel T π.tail ∘ₖ step0
  let prepend : X × ((Fin N → X × U) × X) → (Fin (N + 1) → X × U) × X :=
    fun p ↦ (Fin.cons (α := fun _ ↦ X × U) (p.1, π.act 0 p.1) p.2.1, p.2.2)
  have h_prep_meas : Measurable prepend :=
    (measurable_finCons (measurable_fst.prodMk ((π.measurable_act 0).comp measurable_fst))
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have h_prep0_meas : Measurable (fun ω' : (Fin N → X × U) × X ↦ prepend (x₀, ω')) :=
    h_prep_meas.comp (measurable_const.prodMk measurable_id)
  ext s hs
  rw [trajKernel, Kernel.map_apply' _ h_prep_meas _ hs, Kernel.prod_apply, Kernel.id_apply,
    Measure.prod_apply (h_prep_meas hs),
    lintegral_dirac' _ (measurable_measure_prodMk_left (h_prep_meas hs)),
    Measure.map_apply h_prep0_meas hs]
  have h_rest : rest x₀ = (T (x₀, π.act 0 x₀)).bind (trajKernel T π.tail) := by
    rw [Kernel.comp_apply, Kernel.comap_apply]
  rw [h_rest]; rfl

/-- One-step disintegration of Bochner integrals against `trajKernel T π x₀` at horizon `N + 1`. -/
theorem integral_trajKernel_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (π : DetMarkovPolicy X U (N + 1)) (x₀ : X) {F : (Fin (N + 1) → X × U) × X → E}
    (hF : Integrable F (trajKernel T π x₀)) :
    ∫ ω, F ω ∂(trajKernel T π x₀) =
      ∫ x₁, (∫ ω', F (Fin.cons (α := fun _ ↦ X × U) (x₀, π.act 0 x₀) ω'.1, ω'.2)
        ∂(trajKernel T π.tail x₁)) ∂(T (x₀, π.act 0 x₀)) := by
  let prepend₀ : (Fin N → X × U) × X → (Fin (N + 1) → X × U) × X :=
    fun ω' ↦ (Fin.cons (α := fun _ ↦ X × U) (x₀, π.act 0 x₀) ω'.1, ω'.2)
  have h_prep_meas : Measurable prepend₀ :=
    (measurable_finCons measurable_const measurable_fst).prodMk measurable_snd
  have hF_meas : AEStronglyMeasurable F
      (((T (x₀, π.act 0 x₀)).bind (trajKernel T π.tail)).map prepend₀) := by
    simpa [trajKernel_succ] using hF.aestronglyMeasurable
  have hF_comp : Integrable (F ∘ prepend₀) ((T (x₀, π.act 0 x₀)).bind (trajKernel T π.tail)) :=
    (integrable_map_measure hF_meas h_prep_meas.aemeasurable).mp
      (by simpa [trajKernel_succ] using hF)
  rw [trajKernel_succ, integral_map h_prep_meas.aemeasurable hF_meas]
  exact integral_bind_kernel (T (x₀, π.act 0 x₀)) (trajKernel T π.tail) hF_comp

/-- Expected cumulative stage and terminal cost under deterministic Markov policy $\pi$ starting
from initial state $x_0$. -/
noncomputable def expectedTrajCost {N : ℕ} (M : KernelMDP X U N)
    (π : DetMarkovPolicy X U N) (x₀ : X) : ℝ :=
  ∫ ω, (M.terminalCost ω.2 + ∑ k : Fin N, M.stageCost k (ω.1 k).1 (ω.1 k).2)
    ∂(trajKernel M.kernel π x₀)

lemma expectedTrajCost_def {N : ℕ} (M : KernelMDP X U N) (π : DetMarkovPolicy X U N) (x₀ : X) :
    expectedTrajCost M π x₀ =
      ∫ ω, (M.terminalCost ω.2 + ∑ k : Fin N, M.stageCost k (ω.1 k).1 (ω.1 k).2)
        ∂(trajKernel M.kernel π x₀) := rfl

@[simp] theorem expectedTrajCost_zero (M : KernelMDP X U 0) (π : DetMarkovPolicy X U 0)
    (x₀ : X) : expectedTrajCost M π x₀ = M.terminalCost x₀ := by
  rw [expectedTrajCost, trajKernel_zero]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact integral_dirac' (fun ω ↦ M.terminalCost ω.2) ((Fin.elim0 : Fin 0 → X × U), x₀)
    (M.measurable_terminalCost.comp measurable_snd).stronglyMeasurable

/-- Joint measurability of the cumulative finite-horizon cost functional on trajectory space. -/
lemma measurable_trajCostIntegrand [TopologicalSpace U] [SecondCountableTopology U]
    [PseudoMetrizableSpace U] [BorelSpace U] {N : ℕ} (M : KernelMDP X U N)
    (h_cont : ∀ k x, Continuous (M.stageCost k x)) :
    Measurable fun ω : (Fin N → X × U) × X ↦
      M.terminalCost ω.2 + ∑ k : Fin N, M.stageCost k (ω.1 k).1 (ω.1 k).2 := by
  refine (M.measurable_terminalCost.comp measurable_snd).add ?_
  refine Finset.measurable_fun_sum Finset.univ fun k _ ↦ ?_
  exact (measurable_caratheodory_comp (Z := X × U) (F := fun p u ↦ M.stageCost k p.1 u)
    (fun u ↦ (M.measurable_stageCost k u).comp measurable_fst)
    (fun p ↦ h_cont k p.1) measurable_snd).comp ((measurable_pi_apply k).comp measurable_fst)

/-- Uniform bound on the cumulative finite-horizon cost functional when stage and terminal costs
are uniformly bounded. -/
lemma bounded_trajCostIntegrand {N : ℕ} (M : KernelMDP X U N)
    (h_stage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |M.stageCost k x u| ≤ C)
    (h_term_bdd : ∃ C : ℝ, ∀ x, |M.terminalCost x| ≤ C) :
    ∃ C : ℝ, ∀ ω : (Fin N → X × U) × X,
      |M.terminalCost ω.2 + ∑ k : Fin N, M.stageCost k (ω.1 k).1 (ω.1 k).2| ≤ C := by
  classical
  obtain ⟨C_term, hC_term⟩ := h_term_bdd
  choose C_stage hC_stage using h_stage_bdd
  refine ⟨C_term + ∑ k : Fin N, C_stage k, fun ω ↦ (abs_add_le _ _).trans (add_le_add
    (hC_term ω.2) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ hC_stage k (ω.1 k).1 (ω.1 k).2)))⟩

/-- One-step decomposition of expected cumulative trajectory cost along a prepended state-action
pair `(x₀, u₀)`. -/
lemma integral_trajCost_cons [TopologicalSpace U] [SecondCountableTopology U]
    [PseudoMetrizableSpace U] [BorelSpace U] {N : ℕ} (M : KernelMDP X U (N + 1))
    (h_cont : ∀ k x, Continuous (M.stageCost k x))
    (h_stage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |M.stageCost k x u| ≤ C)
    (h_term_bdd : ∃ C : ℝ, ∀ x, |M.terminalCost x| ≤ C)
    (μ : Measure ((Fin N → X × U) × X)) [IsProbabilityMeasure μ] (x₀ : X) (u₀ : U) :
    (∫ ω', (M.terminalCost ω'.2 + ∑ k : Fin (N + 1),
        M.stageCost k ((Fin.cons (α := fun _ ↦ X × U) (x₀, u₀) ω'.1) k).1
          ((Fin.cons (α := fun _ ↦ X × U) (x₀, u₀) ω'.1) k).2) ∂μ) = M.stageCost 0 x₀ u₀ +
      ∫ ω', (M.tail.terminalCost ω'.2 + ∑ k : Fin N, M.tail.stageCost k (ω'.1 k).1 (ω'.1 k).2)
        ∂μ := by
  have h_eq : (fun ω' : (Fin N → X × U) × X ↦ M.terminalCost ω'.2 + ∑ k : Fin (N + 1),
      M.stageCost k ((Fin.cons (α := fun _ ↦ X × U) (x₀, u₀) ω'.1) k).1
        ((Fin.cons (α := fun _ ↦ X × U) (x₀, u₀) ω'.1) k).2) = fun ω' ↦ M.stageCost 0 x₀ u₀ +
      (M.tail.terminalCost ω'.2 + ∑ k : Fin N, M.tail.stageCost k (ω'.1 k).1 (ω'.1 k).2) := by
    ext ω'; simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      KernelMDP.tail_terminalCost, KernelMDP.tail_stageCost]; ring
  rw [h_eq, integral_add (integrable_const _) (integrable_of_bounded_measurable μ
    (measurable_trajCostIntegrand M.tail fun k x ↦ h_cont k.succ x)
    (bounded_trajCostIntegrand M.tail (fun k ↦ h_stage_bdd k.succ) h_term_bdd)),
    MeasureTheory.integral_const]; simp

theorem expectedTrajCost_succ [TopologicalSpace U] [SecondCountableTopology U]
    [PseudoMetrizableSpace U] [BorelSpace U] {N : ℕ} (M : KernelMDP X U (N + 1))
    (h_cont : ∀ k x, Continuous (M.stageCost k x))
    (h_stage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |M.stageCost k x u| ≤ C)
    (h_term_bdd : ∃ C : ℝ, ∀ x, |M.terminalCost x| ≤ C)
    (π : DetMarkovPolicy X U (N + 1)) (x₀ : X) :
    expectedTrajCost M π x₀ = M.stageCost 0 x₀ (π.act 0 x₀) +
      ∫ x₁, expectedTrajCost M.tail π.tail x₁ ∂(M.kernel (x₀, π.act 0 x₀)) := by
  rw [expectedTrajCost, integral_trajKernel_succ M.kernel π x₀ (integrable_of_bounded_measurable _
    (measurable_trajCostIntegrand M h_cont) (bounded_trajCostIntegrand M h_stage_bdd h_term_bdd))]
  simp_rw [integral_trajCost_cons M h_cont h_stage_bdd h_term_bdd _ x₀ (π.act 0 x₀)]
  have h_tail_meas : Measurable fun x₁ ↦ expectedTrajCost M.tail π.tail x₁ :=
    ((measurable_trajCostIntegrand M.tail
      fun k x ↦ h_cont k.succ x).stronglyMeasurable.integral_kernel).measurable
  obtain ⟨C_tail, hC_tail⟩ :=
    bounded_trajCostIntegrand M.tail (fun k ↦ h_stage_bdd k.succ) h_term_bdd
  have h_int_outer := integrable_of_bounded_measurable (M.kernel (x₀, π.act 0 x₀))
    h_tail_meas ⟨max C_tail 0, fun x₁ ↦ abs_integral_le_of_bounded _ hC_tail⟩
  change ∫ x₁, (M.stageCost 0 x₀ (π.act 0 x₀) + expectedTrajCost M.tail π.tail x₁)
    ∂(M.kernel (x₀, π.act 0 x₀)) = _
  rw [integral_add (integrable_const _) h_int_outer, MeasureTheory.integral_const]; simp

/-- Expected terminal cost under deterministic Markov policy $\pi$ starting from $x_0$. -/
noncomputable def expectedTrajTerminal (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (g : X → ℝ) (π : DetMarkovPolicy X U N) (x₀ : X) : ℝ :=
  ∫ ω, g ω.2 ∂(trajKernel T π x₀)

lemma expectedTrajTerminal_def (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (g : X → ℝ) (π : DetMarkovPolicy X U N) (x₀ : X) :
    expectedTrajTerminal T g π x₀ = ∫ ω, g ω.2 ∂(trajKernel T π x₀) := rfl

@[simp] theorem expectedTrajTerminal_zero (T : Kernel (X × U) X) [IsMarkovKernel T] {g : X → ℝ}
    (hg : Measurable g) (π : DetMarkovPolicy X U 0) (x₀ : X) :
    expectedTrajTerminal T g π x₀ = g x₀ := by
  rw [expectedTrajTerminal, trajKernel_zero]
  exact integral_dirac' (fun ω ↦ g ω.2) ((Fin.elim0 : Fin 0 → X × U), x₀)
    (hg.comp measurable_snd).stronglyMeasurable

theorem expectedTrajTerminal_succ (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ} {g : X → ℝ}
    (hg : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (π : DetMarkovPolicy X U (N + 1)) (x₀ : X) :
    expectedTrajTerminal T g π x₀ =
      ∫ x₁, expectedTrajTerminal T g π.tail x₁ ∂(T (x₀, π.act 0 x₀)) := by
  obtain ⟨C, hC⟩ := hg_bdd
  exact integral_trajKernel_succ T π x₀
    (integrable_of_bounded_measurable _ (hg.comp measurable_snd) ⟨C, fun ω ↦ hC ω.2⟩)

/-- Smallest $\sigma$-algebra on `DetMarkovPolicy X U N` making the trajectory event probability
$\pi \mapsto \mathbb{P}_{x}^\pi(s)$ measurable for every initial state $x \in X$ and measurable
trajectory event $s$. -/
@[instance_reducible]
noncomputable def trajMeasurableSpace (T : Kernel (X × U) X) [IsMarkovKernel T] (N : ℕ) :
    MeasurableSpace (DetMarkovPolicy X U N) :=
  ⨆ (x : X) (s : {s : Set ((Fin N → X × U) × X) // MeasurableSet s}),
    MeasurableSpace.comap (fun π : DetMarkovPolicy X U N ↦ trajKernel T π x s.1) inferInstance

lemma trajMeasurableSpace_def (T : Kernel (X × U) X) [IsMarkovKernel T] (N : ℕ) :
    trajMeasurableSpace T N =
      ⨆ (x : X) (s : {s : Set ((Fin N → X × U) × X) // MeasurableSet s}),
        MeasurableSpace.comap (fun π : DetMarkovPolicy X U N ↦ trajKernel T π x s.1)
          inferInstance :=
  rfl

theorem measurable_trajKernel_apply (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (x : X) {s : Set ((Fin N → X × U) × X)} (hs : MeasurableSet s) :
    @Measurable (DetMarkovPolicy X U N) ℝ≥0∞ (trajMeasurableSpace T N) _
      (fun π ↦ trajKernel T π x s) := by
  rw [measurable_iff_comap_le]
  refine le_trans ?_ (le_iSup (fun x' : X ↦
    ⨆ s' : {s : Set ((Fin N → X × U) × X) // MeasurableSet s},
      MeasurableSpace.comap (fun π : DetMarkovPolicy X U N ↦ trajKernel T π x' s'.1)
        inferInstance) x)
  exact le_iSup (fun s' : {s : Set ((Fin N → X × U) × X) // MeasurableSet s} ↦
    MeasurableSpace.comap (fun π : DetMarkovPolicy X U N ↦ trajKernel T π x s'.1) inferInstance)
    ⟨s, hs⟩

theorem measurable_trajKernel (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ} (x : X) :
    @Measurable (DetMarkovPolicy X U N) (Measure ((Fin N → X × U) × X))
      (trajMeasurableSpace T N) _ (fun π ↦ trajKernel T π x) := by
  let _ := trajMeasurableSpace T N
  exact Measure.measurable_of_measurable_coe (fun π ↦ trajKernel T π x)
    fun _ hs ↦ measurable_trajKernel_apply T x hs

/-- A mixed policy over a measurable space $P$ of policies, represented by a probability
measure on $P$. -/
@[ext]
structure MixedPolicy (P : Type*) [MeasurableSpace P] where
  /-- Probability law on the policy space $P$. -/
  law : Measure P
  isProbabilityMeasure : IsProbabilityMeasure law

attribute [instance] MixedPolicy.isProbabilityMeasure

/-- Dirac mixed policy concentrated on a single policy $\pi \in P$. -/
noncomputable def MixedPolicy.pure {P : Type*} [MeasurableSpace P] (π : P) : MixedPolicy P where
  law := Measure.dirac π
  isProbabilityMeasure := Measure.dirac.isProbabilityMeasure

@[simp, grind =] lemma MixedPolicy.pure_law {P : Type*} [MeasurableSpace P] (π : P) :
    (MixedPolicy.pure π).law = Measure.dirac π := rfl

/-- Convex combination $p \nu_1 + (1 - p) \nu_2$ of two mixed policies for $p \in [0, 1]$. -/
noncomputable def MixedPolicy.mix {P : Type*} [MeasurableSpace P]
    (ν₁ ν₂ : MixedPolicy P) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : MixedPolicy P where
  law := ENNReal.ofReal p • ν₁.law + ENNReal.ofReal (1 - p) • ν₂.law
  isProbabilityMeasure := ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]⟩

@[simp, grind =] lemma MixedPolicy.mix_law {P : Type*} [MeasurableSpace P]
    (ν₁ ν₂ : MixedPolicy P) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ν₁.mix ν₂ p hp0 hp1).law = ENNReal.ofReal p • ν₁.law + ENNReal.ofReal (1 - p) • ν₂.law := rfl

/-- Mixture trajectory probability measure induced by a mixed Markov policy $\nu$ starting from
initial state $x_0$. -/
noncomputable def mixedTrajMeasure (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace T N)) (x₀ : X) :
    Measure ((Fin N → X × U) × X) :=
  @Measure.bind (DetMarkovPolicy X U N) _ (trajMeasurableSpace T N) _
    (@MixedPolicy.law _ (trajMeasurableSpace T N) ν) (fun π ↦ trajKernel T π x₀)

lemma mixedTrajMeasure_def (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace T N)) (x₀ : X) :
    mixedTrajMeasure T ν x₀ =
      @Measure.bind (DetMarkovPolicy X U N) _ (trajMeasurableSpace T N) _
        (@MixedPolicy.law _ (trajMeasurableSpace T N) ν) (fun π ↦ trajKernel T π x₀) := rfl

instance isProbabilityMeasure_mixedTrajMeasure (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace T N)) (x₀ : X) :
    IsProbabilityMeasure (mixedTrajMeasure T ν x₀) := by
  let _ := trajMeasurableSpace T N
  exact ⟨by
    rw [mixedTrajMeasure,
      Measure.bind_apply MeasurableSet.univ (measurable_trajKernel T x₀).aemeasurable]
    simp⟩

theorem mixedTrajMeasure_apply (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace T N)) (x₀ : X)
    {s : Set ((Fin N → X × U) × X)} (hs : MeasurableSet s) :
    mixedTrajMeasure T ν x₀ s =
      ∫⁻ π, trajKernel T π x₀ s ∂(@MixedPolicy.law _ (trajMeasurableSpace T N) ν) := by
  let _ := trajMeasurableSpace T N
  exact Measure.bind_apply hs (measurable_trajKernel T x₀).aemeasurable

@[simp] theorem mixedTrajMeasure_pure (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (π : DetMarkovPolicy X U N) (x₀ : X) :
    mixedTrajMeasure T (@MixedPolicy.pure (DetMarkovPolicy X U N) (trajMeasurableSpace T N) π) x₀ =
      trajKernel T π x₀ := by
  let _ := trajMeasurableSpace T N
  rw [mixedTrajMeasure, MixedPolicy.pure_law]
  exact Measure.dirac_bind (measurable_trajKernel T x₀) π

theorem mixedTrajMeasure_mix (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (ν₁ ν₂ : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace T N))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₀ : X) :
    mixedTrajMeasure T (@MixedPolicy.mix _ (trajMeasurableSpace T N) ν₁ ν₂ p hp0 hp1) x₀ =
      ENNReal.ofReal p • mixedTrajMeasure T ν₁ x₀ +
        ENNReal.ofReal (1 - p) • mixedTrajMeasure T ν₂ x₀ := by
  let _ := trajMeasurableSpace T N
  ext s hs
  rw [mixedTrajMeasure_apply T _ x₀ hs, MixedPolicy.mix_law, add_apply, smul_apply, smul_apply,
    mixedTrajMeasure_apply T ν₁ x₀ hs, mixedTrajMeasure_apply T ν₂ x₀ hs,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]

private noncomputable def trajEvalKernel (T : Kernel (X × U) X) [IsMarkovKernel T]
    (N : ℕ) (x₀ : X) :
    @Kernel (DetMarkovPolicy X U N) ((Fin N → X × U) × X) (trajMeasurableSpace T N) inferInstance :=
  @Kernel.mk (DetMarkovPolicy X U N) ((Fin N → X × U) × X) (trajMeasurableSpace T N) inferInstance
    (fun π ↦ trajKernel T π x₀) (measurable_trajKernel T x₀)

private lemma isMarkovKernel_trajEvalKernel (T : Kernel (X × U) X) [IsMarkovKernel T]
    (N : ℕ) (x₀ : X) :
    @IsMarkovKernel (DetMarkovPolicy X U N) ((Fin N → X × U) × X)
      (trajMeasurableSpace T N) inferInstance (trajEvalKernel T N x₀) := by
  let _ := trajMeasurableSpace T N
  exact ⟨fun π ↦ show IsProbabilityMeasure (trajKernel T π x₀) from inferInstance⟩

private lemma integral_mixedTrajMeasure (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace T N)) (x₀ : X)
    {F : (Fin N → X × U) × X → ℝ} (hF : Integrable F (mixedTrajMeasure T ν x₀)) :
    ∫ ω, F ω ∂(mixedTrajMeasure T ν x₀) = ∫ π, (∫ ω, F ω ∂(trajKernel T π x₀))
      ∂(@MixedPolicy.law _ (trajMeasurableSpace T N) ν) := by
  let _ := trajMeasurableSpace T N
  have _ := isMarkovKernel_trajEvalKernel T N x₀
  exact integral_bind_kernel ν.law (trajEvalKernel T N x₀) hF

/-- Integrability of policy-level expected trajectory integrals under a mixed Markov policy. -/
lemma integrable_integral_trajKernel (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace T N)) (x₀ : X)
    {F : (Fin N → X × U) × X → ℝ} (hF : Integrable F (mixedTrajMeasure T ν x₀)) :
    Integrable (fun π ↦ ∫ ω, F ω ∂(trajKernel T π x₀))
      (@MixedPolicy.law _ (trajMeasurableSpace T N) ν) := by
  let _ := trajMeasurableSpace T N
  have _ := isMarkovKernel_trajEvalKernel T N x₀
  exact integrable_bind_kernel ν.law (trajEvalKernel T N x₀) hF

/-- Expected cumulative stage and terminal cost under a mixed Markov policy $\nu$ starting from
initial state $x_0$. -/
noncomputable def expectedMixedCost {N : ℕ} (M : KernelMDP X U N)
    (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N)) (x₀ : X) : ℝ :=
  ∫ ω, (M.terminalCost ω.2 + ∑ k : Fin N, M.stageCost k (ω.1 k).1 (ω.1 k).2)
    ∂(mixedTrajMeasure M.kernel ν x₀)

lemma expectedMixedCost_def {N : ℕ} (M : KernelMDP X U N)
    (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N)) (x₀ : X) :
    expectedMixedCost M ν x₀ =
      ∫ ω, (M.terminalCost ω.2 + ∑ k : Fin N, M.stageCost k (ω.1 k).1 (ω.1 k).2)
        ∂(mixedTrajMeasure M.kernel ν x₀) := rfl

@[simp] theorem expectedMixedCost_pure {N : ℕ} (M : KernelMDP X U N)
    (π : DetMarkovPolicy X U N) (x₀ : X) :
    expectedMixedCost M
      (@MixedPolicy.pure (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N) π) x₀ =
      expectedTrajCost M π x₀ := by
  rw [expectedMixedCost, mixedTrajMeasure_pure, expectedTrajCost]

theorem expectedMixedCost_eq_integral [TopologicalSpace U] [SecondCountableTopology U]
    [PseudoMetrizableSpace U] [BorelSpace U] {N : ℕ} (M : KernelMDP X U N)
    (h_cont : ∀ k x, Continuous (M.stageCost k x))
    (h_stage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |M.stageCost k x u| ≤ C)
    (h_term_bdd : ∃ C : ℝ, ∀ x, |M.terminalCost x| ≤ C)
    (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N)) (x₀ : X) :
    expectedMixedCost M ν x₀ = ∫ π, expectedTrajCost M π x₀
      ∂(@MixedPolicy.law _ (trajMeasurableSpace M.kernel N) ν) :=
  integral_mixedTrajMeasure M.kernel ν x₀ (integrable_of_bounded_measurable _
    (measurable_trajCostIntegrand M h_cont) (bounded_trajCostIntegrand M h_stage_bdd h_term_bdd))

theorem expectedMixedCost_mix [TopologicalSpace U] [SecondCountableTopology U]
    [PseudoMetrizableSpace U] [BorelSpace U] {N : ℕ} (M : KernelMDP X U N)
    (h_cont : ∀ k x, Continuous (M.stageCost k x))
    (h_stage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |M.stageCost k x u| ≤ C)
    (h_term_bdd : ∃ C : ℝ, ∀ x, |M.terminalCost x| ≤ C)
    (ν₁ ν₂ : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₀ : X) :
    expectedMixedCost M (@MixedPolicy.mix _ (trajMeasurableSpace M.kernel N) ν₁ ν₂ p hp0 hp1) x₀ =
      p * expectedMixedCost M ν₁ x₀ + (1 - p) * expectedMixedCost M ν₂ x₀ := by
  let _ := trajMeasurableSpace M.kernel N
  have hΦ_int : ∀ μ : Measure ((Fin N → X × U) × X), [IsFiniteMeasure μ] →
      Integrable (fun ω : (Fin N → X × U) × X ↦
        M.terminalCost ω.2 + ∑ k : Fin N, M.stageCost k (ω.1 k).1 (ω.1 k).2) μ :=
    fun μ _ ↦ integrable_of_bounded_measurable μ (measurable_trajCostIntegrand M h_cont)
      (bounded_trajCostIntegrand M h_stage_bdd h_term_bdd)
  rw [expectedMixedCost, mixedTrajMeasure_mix]
  exact integral_mix_measure _ _ p hp0 hp1 (hΦ_int _) (hΦ_int _)

/-- Expected terminal cost under a mixed Markov policy $\nu$ starting from $x_0$. -/
noncomputable def expectedMixedTerminal (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (g : X → ℝ) (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace T N)) (x₀ : X) : ℝ :=
  ∫ ω, g ω.2 ∂(mixedTrajMeasure T ν x₀)

lemma expectedMixedTerminal_def (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (g : X → ℝ) (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace T N)) (x₀ : X) :
    expectedMixedTerminal T g ν x₀ = ∫ ω, g ω.2 ∂(mixedTrajMeasure T ν x₀) := rfl

@[simp] theorem expectedMixedTerminal_pure (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (g : X → ℝ) (π : DetMarkovPolicy X U N) (x₀ : X) :
    expectedMixedTerminal T g
      (@MixedPolicy.pure (DetMarkovPolicy X U N) (trajMeasurableSpace T N) π) x₀ =
      expectedTrajTerminal T g π x₀ := by
  rw [expectedMixedTerminal, mixedTrajMeasure_pure, expectedTrajTerminal]

theorem expectedMixedTerminal_eq_integral (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    {g : X → ℝ} (hg : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace T N)) (x₀ : X) :
    expectedMixedTerminal T g ν x₀ =
      ∫ π, expectedTrajTerminal T g π x₀ ∂(@MixedPolicy.law _ (trajMeasurableSpace T N) ν) := by
  obtain ⟨C, hC⟩ := hg_bdd
  exact integral_mixedTrajMeasure T ν x₀
    (integrable_of_bounded_measurable _ (hg.comp measurable_snd) ⟨C, fun ω ↦ hC ω.2⟩)

theorem expectedMixedTerminal_mix (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    {g : X → ℝ} (hg : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (ν₁ ν₂ : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace T N))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₀ : X) :
    expectedMixedTerminal T g
      (@MixedPolicy.mix _ (trajMeasurableSpace T N) ν₁ ν₂ p hp0 hp1) x₀ =
      p * expectedMixedTerminal T g ν₁ x₀ + (1 - p) * expectedMixedTerminal T g ν₂ x₀ := by
  let _ := trajMeasurableSpace T N
  obtain ⟨C, hC⟩ := hg_bdd
  have hg_int : ∀ μ : Measure ((Fin N → X × U) × X), [IsFiniteMeasure μ] →
      Integrable (fun ω : (Fin N → X × U) × X ↦ g ω.2) μ :=
    fun μ _ ↦ integrable_of_bounded_measurable μ (hg.comp measurable_snd) ⟨C, fun ω ↦ hC ω.2⟩
  rw [expectedMixedTerminal, mixedTrajMeasure_mix]
  exact integral_mix_measure _ _ p hp0 hp1 (hg_int _) (hg_int _)

/-- Reindex a history-dependent action kernel along an index equality `a = b`. -/
noncomputable def reindexActionKernel {a b : ℕ} (h : a = b) (κ : Kernel (Fin a → X) U) :
    Kernel (Fin b → X) U :=
  κ.comap (fun f ↦ f ∘ Fin.cast h) (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

instance isMarkovKernel_reindexActionKernel {a b : ℕ} (h : a = b) (κ : Kernel (Fin a → X) U)
    [IsMarkovKernel κ] : IsMarkovKernel (reindexActionKernel h κ) := by
  rw [reindexActionKernel]; exact Kernel.IsMarkovKernel.comap _ _

/-- Prepend a fixed initial state `x₀` to the history input of an action kernel. -/
noncomputable def consActionKernel (x₀ : X) {a b : ℕ} (h : a = b + 1)
    (κ : Kernel (Fin a → X) U) : Kernel (Fin b → X) U :=
  κ.comap (fun f ↦ (Fin.cons (α := fun _ ↦ X) x₀ f) ∘ Fin.cast h) (measurable_pi_iff.mpr fun _ ↦
    (measurable_pi_apply _).comp (measurable_finCons measurable_const measurable_id))

instance isMarkovKernel_consActionKernel (x₀ : X) {a b : ℕ} (h : a = b + 1)
    (κ : Kernel (Fin a → X) U) [IsMarkovKernel κ] :
    IsMarkovKernel (consActionKernel x₀ h κ) := by
  rw [consActionKernel]; exact Kernel.IsMarkovKernel.comap _ _

/-- Recursive auxiliary trajectory kernel for history-dependent causal policies starting from prefix
history length `m + 1`. -/
noncomputable def causalTrajAux (T : Kernel (X × U) X) [IsMarkovKernel T] :
    ∀ {N : ℕ} (m : ℕ) (κ : ∀ k : Fin N, Kernel (Fin (m + k.val + 1) → X) U)
      (_ : ∀ k : Fin N, IsMarkovKernel (κ k)), Kernel (Fin (m + 1) → X) ((Fin N → X × U) × X)
  | 0, m, _, _ => Kernel.deterministic
      (fun h : Fin (m + 1) → X ↦ ((Fin.elim0 : Fin 0 → X × U), h (Fin.last m)))
      (measurable_const.prodMk (measurable_pi_apply (Fin.last m)))
  | N + 1, m, κ, hκ =>
      let κ₀ : Kernel (Fin (m + 1) → X) U :=
        reindexActionKernel (by have h0 := Fin.val_zero (N + 1); omega) (κ 0)
      let stepNext : Kernel ((Fin (m + 1) → X) × U) X := T.comap (fun p ↦ (p.1 (Fin.last m), p.2))
        (((measurable_pi_apply (Fin.last m)).comp measurable_fst).prodMk measurable_snd)
      let κTail : ∀ k : Fin N, Kernel (Fin (m + 1 + k.val + 1) → X) U :=
        fun k ↦ reindexActionKernel (by have hk := Fin.val_succ k; omega) (κ k.succ)
      have hκTail : ∀ k : Fin N, IsMarkovKernel (κTail k) := fun k ↦
        have _ := hκ k.succ; inferInstance
      let tailK := (causalTrajAux T (m + 1) κTail hκTail).comap
        (fun p : ((Fin (m + 1) → X) × U) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1.1 p.2)
        (measurable_snoc (measurable_fst.comp measurable_fst) measurable_snd)
      ((Kernel.id ×ₖ tailK) ∘ₖ kernelBindProd κ₀ stepNext).map
        (fun q ↦ (Fin.cons (α := fun _ ↦ X × U) (q.1.1.1 (Fin.last m), q.1.1.2) q.2.1, q.2.2))

lemma isMarkovKernel_causalTrajAux (T : Kernel (X × U) X) [IsMarkovKernel T] :
    ∀ {N : ℕ} (m : ℕ) (κ : ∀ k : Fin N, Kernel (Fin (m + k.val + 1) → X) U)
      (hκ : ∀ k : Fin N, IsMarkovKernel (κ k)), IsMarkovKernel (causalTrajAux T m κ hκ)
  | 0, _, _, _ => by rw [causalTrajAux]; infer_instance
  | N + 1, m, κ, hκ => by
      rw [causalTrajAux]; have h0 : IsMarkovKernel (κ 0) := hκ 0
      let κ₀ : Kernel (Fin (m + 1) → X) U :=
        reindexActionKernel (by have h0 := Fin.val_zero (N + 1); omega) (κ 0)
      have h_step : IsMarkovKernel (T.comap (fun p : (Fin (m + 1) → X) × U ↦
          (p.1 (Fin.last m), p.2))
          (((measurable_pi_apply (Fin.last m)).comp measurable_fst).prodMk measurable_snd)) :=
        Kernel.IsMarkovKernel.comap _ _
      have h_kHUX := isMarkovKernel_kernelBindProd κ₀ _ inferInstance h_step
      let κTail : ∀ k : Fin N, Kernel (Fin (m + 1 + k.val + 1) → X) U :=
        fun k ↦ reindexActionKernel (by have hk := Fin.val_succ k; omega) (κ k.succ)
      have hκTail : ∀ k : Fin N, IsMarkovKernel (κTail k) := fun k ↦
        have _ := hκ k.succ; inferInstance
      let tailKernel := causalTrajAux T (m + 1) κTail hκTail
      have _ := isMarkovKernel_causalTrajAux T (m + 1) κTail hκTail
      have h_tailK : IsMarkovKernel (tailKernel.comap
          (fun p : ((Fin (m + 1) → X) × U) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1.1 p.2)
          (measurable_snoc (measurable_fst.comp measurable_fst) measurable_snd)) :=
        Kernel.IsMarkovKernel.comap tailKernel _
      exact isMarkovKernel_map_comp_id_prod h_kHUX h_tailK
        ((measurable_finCons (((measurable_pi_apply (Fin.last m)).comp
          (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_fst)))
          (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))

private lemma integral_causalTrajAux_succ (T : Kernel (X × U) X) [IsMarkovKernel T]
    {N : ℕ} (m : ℕ) (κ : ∀ k : Fin (N + 1), Kernel (Fin (m + k.val + 1) → X) U)
    (hκ : ∀ k : Fin (N + 1), IsMarkovKernel (κ k)) (h : Fin (m + 1) → X)
    {F : (Fin (N + 1) → X × U) × X → ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ ω, |F ω| ≤ C) :
    ∫ ω, F ω ∂(causalTrajAux T m κ hκ h) =
      ∫ u₀, (∫ x₁, (∫ ω', F (Fin.cons (α := fun _ ↦ X × U) (h (Fin.last m), u₀) ω'.1, ω'.2)
        ∂(causalTrajAux T (m + 1)
          (fun k : Fin N ↦ reindexActionKernel (by have hk := Fin.val_succ k; omega) (κ k.succ))
          (fun k ↦ have _ := hκ k.succ; inferInstance)
          (Fin.snoc (α := fun _ ↦ X) h x₁))) ∂(T (h (Fin.last m), u₀)))
        ∂(reindexActionKernel (by have h0 := Fin.val_zero (N + 1); omega) (κ 0) h) := by
  obtain ⟨C, hC⟩ := hF_bdd
  have h0 : IsMarkovKernel (κ 0) := hκ 0
  let κ₀ : Kernel (Fin (m + 1) → X) U :=
    reindexActionKernel (by have h0 := Fin.val_zero (N + 1); omega) (κ 0)
  let stepNext : Kernel ((Fin (m + 1) → X) × U) X := T.comap (fun p ↦ (p.1 (Fin.last m), p.2))
    (((measurable_pi_apply (Fin.last m)).comp measurable_fst).prodMk measurable_snd)
  have h_step : IsMarkovKernel stepNext := Kernel.IsMarkovKernel.comap _ _
  let κTail : ∀ k : Fin N, Kernel (Fin (m + 1 + k.val + 1) → X) U :=
    fun k ↦ reindexActionKernel (by have hk := Fin.val_succ k; omega) (κ k.succ)
  have hκTail : ∀ k : Fin N, IsMarkovKernel (κTail k) := fun k ↦
    have _ := hκ k.succ; inferInstance
  let tailKernel := causalTrajAux T (m + 1) κTail hκTail
  have _ := isMarkovKernel_causalTrajAux T (m + 1) κTail hκTail
  let tailK := tailKernel.comap
    (fun p : ((Fin (m + 1) → X) × U) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1.1 p.2)
    (measurable_snoc (measurable_fst.comp measurable_fst) measurable_snd)
  have h_tail : IsMarkovKernel tailK := Kernel.IsMarkovKernel.comap _ _
  have h_kHUX := isMarkovKernel_kernelBindProd κ₀ stepNext inferInstance h_step
  have _ := isMarkovKernel_comp_id_prod h_kHUX h_tail
  let prepend : (((Fin (m + 1) → X) × U) × X) × ((Fin N → X × U) × X) →
      (Fin (N + 1) → X × U) × X :=
    fun q ↦ (Fin.cons (α := fun _ ↦ X × U) (q.1.1.1 (Fin.last m), q.1.1.2) q.2.1, q.2.2)
  have h_prep_meas : Measurable prepend :=
    (measurable_finCons (((measurable_pi_apply (Fin.last m)).comp
      (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_fst)))
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  rw [causalTrajAux]
  change ∫ ω, F ω ∂(((Kernel.id ×ₖ tailK) ∘ₖ kernelBindProd κ₀ stepNext).map prepend h) = _
  rw [Kernel.map_apply _ h_prep_meas,
    integral_map h_prep_meas.aemeasurable hF_meas.aestronglyMeasurable]
  change ∫ z, (F ∘ prepend) z ∂((Kernel.id ×ₖ tailK) ∘ₖ kernelBindProd κ₀ stepNext) h = _
  rw [Kernel.integral_comp (integrable_of_bounded_measurable _ (hF_meas.comp h_prep_meas)
    ⟨C, fun q ↦ hC (prepend q)⟩)]
  have h_mid : ∀ p : ((Fin (m + 1) → X) × U) × X,
      (∫ q, (F ∘ prepend) q ∂((Kernel.id ×ₖ tailK) p)) =
        ∫ ω', F (prepend (p, ω')) ∂(tailK p) := fun p ↦ by
    rw [Kernel.prod_apply, Kernel.id_apply, MeasureTheory.integral_prod (F ∘ prepend)
      (integrable_of_bounded_measurable _ (hF_meas.comp h_prep_meas) ⟨C, fun q ↦ hC (prepend q)⟩)]
    exact integral_dirac' (fun p' ↦ ∫ ω', F (prepend (p', ω')) ∂(tailK p)) p
      ((hF_meas.comp h_prep_meas).stronglyMeasurable.integral_kernel_prod_right'
        (κ := Kernel.const (((Fin (m + 1) → X) × U) × X) (tailK p)))
  simp_rw [h_mid]
  let G : ((Fin (m + 1) → X) × U) × X → ℝ := fun p ↦ ∫ ω', F (prepend (p, ω')) ∂(tailK p)
  have hG_meas : Measurable G :=
    ((hF_meas.comp h_prep_meas).stronglyMeasurable.integral_kernel_prod_right').measurable
  exact integral_kernelBindProd κ₀ stepNext h hG_meas
    ⟨max C 0, fun p ↦ abs_integral_le_of_bounded _ (fun ω' ↦ hC (prepend (p, ω')))⟩

private lemma causalTrajAux_cons (T : Kernel (X × U) X) [IsMarkovKernel T] :
    ∀ {N : ℕ} (m : ℕ) (x₀ : X) (κ : ∀ k : Fin N, Kernel (Fin ((m + 1) + k.val + 1) → X) U)
      (hκ : ∀ k : Fin N, IsMarkovKernel (κ k)) (h : Fin (m + 1) → X),
      causalTrajAux T (m + 1) κ hκ (Fin.cons (α := fun _ ↦ X) x₀ h) =
        causalTrajAux T m (fun k : Fin N ↦ consActionKernel x₀ (by omega) (κ k))
          (fun k ↦ have _ := hκ k; inferInstance) h
  | 0, m, x₀, _, _, h => by
      rw [causalTrajAux, causalTrajAux, Kernel.deterministic_apply, Kernel.deterministic_apply]; rfl
  | N + 1, m, x₀, κ, hκ, h => by
      classical
      have h_mk1 := isMarkovKernel_causalTrajAux T (m + 1) κ hκ
      let κ' : ∀ k : Fin (N + 1), Kernel (Fin (m + k.val + 1) → X) U :=
        fun k ↦ consActionKernel x₀ (by omega) (κ k)
      have hκ' : ∀ k : Fin (N + 1), IsMarkovKernel (κ' k) := fun k ↦
        have _ := hκ k; inferInstance
      have h_mk2 := isMarkovKernel_causalTrajAux T m κ' hκ'
      ext s hs
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ s) (measure_ne_top _ s),
        ← measureReal_def, ← measureReal_def,
        ← integral_indicator_one hs, ← integral_indicator_one hs]
      let F : (Fin (N + 1) → X × U) × X → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
      have hF_meas : Measurable F := measurable_const.indicator hs
      have hF_bdd : ∃ C : ℝ, ∀ ω, |F ω| ≤ C :=
        ⟨1, fun ω ↦ by by_cases hω : ω ∈ s <;> simp [F, hω]⟩
      change ∫ ω, F ω ∂(causalTrajAux T (m + 1) κ hκ (Fin.cons (α := fun _ ↦ X) x₀ h)) =
        ∫ ω, F ω ∂(causalTrajAux T m κ' hκ' h)
      rw [integral_causalTrajAux_succ T (m + 1) κ hκ (Fin.cons (α := fun _ ↦ X) x₀ h)
        hF_meas hF_bdd, integral_causalTrajAux_succ T m κ' hκ' h hF_meas hF_bdd]
      have h_k0 :
          reindexActionKernel (by have h0 := Fin.val_zero (N + 1); omega) (κ 0)
            (Fin.cons (α := fun _ ↦ X) x₀ h) =
          reindexActionKernel (by have h0 := Fin.val_zero (N + 1); omega) (κ' 0) h := by
        dsimp only [κ']
        rw [reindexActionKernel, reindexActionKernel, Kernel.comap_apply, Kernel.comap_apply,
          consActionKernel, Kernel.comap_apply]; congr 1
      rw [h_k0]; congr 1; ext u₀; congr 1; ext x₁
      have h_snoc : Fin.snoc (α := fun _ ↦ X) (Fin.cons (α := fun _ ↦ X) x₀ h) x₁ =
          Fin.cons (α := fun _ ↦ X) x₀ (Fin.snoc (α := fun _ ↦ X) h x₁) := by
        ext i; cases i using Fin.cases with
        | zero => simp
        | succ j => cases j using Fin.lastCases with
          | last => simp
          | cast k =>
              rw [Fin.cons_succ, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
                Fin.cons_succ]
      rw [h_snoc]
      let κTail : ∀ k : Fin N, Kernel (Fin ((m + 2) + k.val + 1) → X) U :=
        fun k ↦ reindexActionKernel (by have hk := Fin.val_succ k; omega) (κ k.succ)
      have hκTail : ∀ k : Fin N, IsMarkovKernel (κTail k) := fun k ↦
        have _ := hκ k.succ; inferInstance
      have h_ih := causalTrajAux_cons T (m + 1) x₀ κTail hκTail (Fin.snoc (α := fun _ ↦ X) h x₁)
      have h_eq_k :
          (fun k : Fin N ↦ consActionKernel x₀
            (show (m + 2) + k.val + 1 = (m + 1 + k.val + 1) + 1 by omega) (κTail k)) =
          (fun k : Fin N ↦
            reindexActionKernel (by have hk := Fin.val_succ k; omega) (κ' k.succ)) := by
        ext k h' t ht; dsimp only [κTail, κ']
        rw [consActionKernel, reindexActionKernel, Kernel.comap_apply, Kernel.comap_apply,
          reindexActionKernel, Kernel.comap_apply, consActionKernel, Kernel.comap_apply]
        congr 2; ext i; cases i using Fin.cases <;> rfl
      have h_eq_aux : ∀ (κ₁ κ₂ : ∀ k : Fin N, Kernel (Fin (m + 1 + k.val + 1) → X) U)
          (h₁ : ∀ k, IsMarkovKernel (κ₁ k)) (h₂ : ∀ k, IsMarkovKernel (κ₂ k)),
          κ₁ = κ₂ → causalTrajAux T (m + 1) κ₁ h₁ = causalTrajAux T (m + 1) κ₂ h₂ := by
        rintro κ₁ _ h₁ h₂ rfl; rfl
      rw [h_ih, h_eq_aux _ _ _ (fun k ↦ have _ := hκ' k.succ; inferInstance) h_eq_k]
      have h_last : Fin.cons (α := fun _ ↦ X) x₀ h (Fin.last (m + 1)) = h (Fin.last m) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      rw [h_last]

/-- Finite-horizon Ionescu–Tulcea trajectory kernel mapping an initial state $x_0 \in X$ to the
induced probability measure on $((X \times U)^N \times X)$ under a causal policy $\pi$. -/
noncomputable def causalTrajKernel (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (π : CausalPolicy X U N) : Kernel X ((Fin N → X × U) × X) :=
  (causalTrajAux T 0 (fun k : Fin N ↦ reindexActionKernel (by omega) (π.actKernel k))
    (fun k ↦ have _ := π.isMarkovKernel k; inferInstance)).comap
    (fun x₀ _ ↦ x₀) (measurable_pi_iff.mpr fun _ ↦ measurable_id)

instance isMarkovKernel_causalTrajKernel (T : Kernel (X × U) X) [IsMarkovKernel T]
    {N : ℕ} (π : CausalPolicy X U N) : IsMarkovKernel (causalTrajKernel T π) := by
  rw [causalTrajKernel]
  have _ := isMarkovKernel_causalTrajAux T 0
    (fun k : Fin N ↦ reindexActionKernel (by omega) (π.actKernel k))
    (fun k ↦ have _ := π.isMarkovKernel k; inferInstance)
  exact Kernel.IsMarkovKernel.comap _ _

@[simp] theorem causalTrajKernel_zero (T : Kernel (X × U) X) [IsMarkovKernel T]
    (π : CausalPolicy X U 0) (x₀ : X) :
    causalTrajKernel T π x₀ = Measure.dirac ((Fin.elim0 : Fin 0 → X × U), x₀) := by
  rw [causalTrajKernel, Kernel.comap_apply, causalTrajAux, Kernel.deterministic_apply]

/-- One-step disintegration of bounded Bochner integrals against `causalTrajKernel T π x₀` at
horizon `N + 1`. -/
lemma integral_causalTrajKernel_succ (T : Kernel (X × U) X) [IsMarkovKernel T]
    {N : ℕ} (π : CausalPolicy X U (N + 1)) (x₀ : X) {F : (Fin (N + 1) → X × U) × X → ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ ω, |F ω| ≤ C) :
    ∫ ω, F ω ∂(causalTrajKernel T π x₀) =
      ∫ u₀, (∫ x₁, (∫ ω', F (Fin.cons (α := fun _ ↦ X × U) (x₀, u₀) ω'.1, ω'.2)
        ∂(causalTrajKernel T (π.tail x₀) x₁)) ∂(T (x₀, u₀)))
        ∂(π.actKernel 0 (fun _ ↦ x₀)) := by
  rw [causalTrajKernel, Kernel.comap_apply,
    integral_causalTrajAux_succ T 0 _ _ (fun _ ↦ x₀) hF_meas hF_bdd]
  have h_k0 : reindexActionKernel (by have h0 := Fin.val_zero (N + 1); omega)
      (reindexActionKernel (show (0 : Fin (N + 1)).val + 1 = 0 + (0 : Fin (N + 1)).val + 1
        by omega) (π.actKernel 0)) (fun _ : Fin 1 ↦ x₀) =
      π.actKernel 0 (fun _ ↦ x₀) := by
    rw [reindexActionKernel, reindexActionKernel, Kernel.comap_apply, Kernel.comap_apply]; congr 2
  rw [h_k0]; congr 1; ext u₀; congr 1; ext x₁
  have h_snoc : Fin.snoc (α := fun _ ↦ X) (fun _ : Fin 1 ↦ x₀) x₁ =
      Fin.cons (α := fun _ ↦ X) x₀ (fun _ : Fin 1 ↦ x₁) := by
    ext i; fin_cases i <;> rfl
  rw [h_snoc, causalTrajAux_cons]
  have h_eq :
      (fun k : Fin N ↦ consActionKernel x₀
        (show 0 + k.succ.val + 1 = (0 + k.val + 1) + 1 by have hk := Fin.val_succ k; omega)
        (reindexActionKernel (by have hk := Fin.val_succ k; omega)
          (reindexActionKernel (show k.succ.val + 1 = 0 + k.succ.val + 1 by omega)
            (π.actKernel k.succ)))) =
      (fun k : Fin N ↦ reindexActionKernel (show k.val + 1 = 0 + k.val + 1 by omega)
        ((π.tail x₀).actKernel k)) := by
    ext k h' s hs
    rw [consActionKernel, reindexActionKernel, reindexActionKernel, Kernel.comap_apply,
      Kernel.comap_apply, Kernel.comap_apply, reindexActionKernel, Kernel.comap_apply,
      CausalPolicy.tail, Kernel.comap_apply]
    congr 2; ext i; cases i using Fin.cases <;> rfl
  have h_aux : ∀ (κ₁ κ₂ : ∀ k : Fin N, Kernel (Fin (0 + k.val + 1) → X) U)
      (h₁ : ∀ k, IsMarkovKernel (κ₁ k)) (h₂ : ∀ k, IsMarkovKernel (κ₂ k)),
      κ₁ = κ₂ → causalTrajAux T 0 κ₁ h₁ = causalTrajAux T 0 κ₂ h₂ := by
    rintro κ₁ _ h₁ h₂ rfl; rfl
  rw [causalTrajKernel, Kernel.comap_apply]
  congr 1
  exact DFunLike.congr_fun (h_aux _ _ _ _ h_eq) _

@[simp] theorem causalTrajKernel_ofMarkov (T : Kernel (X × U) X) [IsMarkovKernel T] :
    ∀ {N : ℕ} (π : DetMarkovPolicy X U N) (x₀ : X),
      causalTrajKernel T (CausalPolicy.ofMarkov π) x₀ = trajKernel T π x₀
  | 0, π, x₀ => by rw [causalTrajKernel_zero, trajKernel_zero]
  | N + 1, π, x₀ => by
      classical
      ext s hs
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ s) (measure_ne_top _ s),
        ← measureReal_def, ← measureReal_def,
        ← integral_indicator_one hs, ← integral_indicator_one hs]
      let F : (Fin (N + 1) → X × U) × X → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
      have hF_meas : Measurable F := measurable_const.indicator hs
      have hF_bdd : ∃ C : ℝ, ∀ ω, |F ω| ≤ C :=
        ⟨1, fun ω ↦ by by_cases hω : ω ∈ s <;> simp [F, hω]⟩
      change ∫ ω, F ω ∂(causalTrajKernel T (CausalPolicy.ofMarkov π) x₀) =
        ∫ ω, F ω ∂(trajKernel T π x₀)
      rw [integral_causalTrajKernel_succ T (CausalPolicy.ofMarkov π) x₀ hF_meas hF_bdd,
        CausalPolicy.ofMarkov_actKernel]
      have h_tail : ∀ x₁,
          causalTrajKernel T ((CausalPolicy.ofMarkov π).tail x₀) x₁ = trajKernel T π.tail x₁ :=
        fun x₁ ↦ (CausalPolicy.tail_ofMarkov π x₀).symm ▸ causalTrajKernel_ofMarkov T π.tail x₁
      simp_rw [h_tail]
      let prep : U × ((Fin N → X × U) × X) → (Fin (N + 1) → X × U) × X :=
        fun q ↦ (Fin.cons (α := fun _ ↦ X × U) (x₀, q.1) q.2.1, q.2.2)
      have h_prep_meas : Measurable prep :=
        (measurable_finCons (measurable_const.prodMk measurable_fst)
          (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
      let η : Kernel U ((Fin N → X × U) × X) :=
        trajKernel T π.tail ∘ₖ (T.comap (fun u₀ ↦ (x₀, u₀)) (measurable_const.prodMk measurable_id))
      have h_eq : (fun u₀ ↦ ∫ x₁, (∫ ω', F (Fin.cons (α := fun _ ↦ X × U) (x₀, u₀) ω'.1, ω'.2)
          ∂(trajKernel T π.tail x₁)) ∂(T (x₀, u₀))) =
          fun u₀ ↦ ∫ ω', F (prep (u₀, ω')) ∂(η u₀) := funext fun u₀ ↦ by
        have h_int_η : Integrable (fun ω' ↦ F (prep (u₀, ω'))) (η u₀) :=
          integrable_of_bounded_measurable _
            (hF_meas.comp (h_prep_meas.comp (measurable_const.prodMk measurable_id)))
            ⟨1, fun ω' ↦ by by_cases hω : prep (u₀, ω') ∈ s <;> simp [F, hω]⟩
        rw [Kernel.integral_comp h_int_η, Kernel.comap_apply]
      rw [h_eq, integral_dirac' (fun u₀ ↦ ∫ ω', F (prep (u₀, ω')) ∂(η u₀)) (π.act 0 x₀)
        (hF_meas.comp h_prep_meas).stronglyMeasurable.integral_kernel_prod_right',
        ← congr_fun h_eq (π.act 0 x₀)]
      exact (integral_trajKernel_succ T π x₀
        (integrable_of_bounded_measurable _ hF_meas hF_bdd)).symm

/-- Expected cumulative stage and terminal cost under a causal policy $\pi$ starting from $x_0$. -/
noncomputable def expectedCausalCost {N : ℕ} (M : KernelMDP X U N)
    (π : CausalPolicy X U N) (x₀ : X) : ℝ :=
  ∫ ω, (M.terminalCost ω.2 + ∑ k : Fin N, M.stageCost k (ω.1 k).1 (ω.1 k).2)
    ∂(causalTrajKernel M.kernel π x₀)

lemma expectedCausalCost_def {N : ℕ} (M : KernelMDP X U N)
    (π : CausalPolicy X U N) (x₀ : X) : expectedCausalCost M π x₀ =
      ∫ ω, (M.terminalCost ω.2 + ∑ k : Fin N, M.stageCost k (ω.1 k).1 (ω.1 k).2)
        ∂(causalTrajKernel M.kernel π x₀) := rfl

@[simp] theorem expectedCausalCost_ofMarkov {N : ℕ} (M : KernelMDP X U N)
    (π : DetMarkovPolicy X U N) (x₀ : X) :
    expectedCausalCost M (CausalPolicy.ofMarkov π) x₀ = expectedTrajCost M π x₀ := by
  rw [expectedCausalCost, causalTrajKernel_ofMarkov, expectedTrajCost]

/-- Expected terminal cost under a causal policy $\pi$ starting from $x_0$. -/
noncomputable def expectedCausalTerminal (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (g : X → ℝ) (π : CausalPolicy X U N) (x₀ : X) : ℝ := ∫ ω, g ω.2 ∂(causalTrajKernel T π x₀)

lemma expectedCausalTerminal_def (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (g : X → ℝ) (π : CausalPolicy X U N) (x₀ : X) :
    expectedCausalTerminal T g π x₀ = ∫ ω, g ω.2 ∂(causalTrajKernel T π x₀) := rfl

@[simp] theorem expectedCausalTerminal_ofMarkov (T : Kernel (X × U) X) [IsMarkovKernel T] {N : ℕ}
    (g : X → ℝ) (π : DetMarkovPolicy X U N) (x₀ : X) :
    expectedCausalTerminal T g (CausalPolicy.ofMarkov π) x₀ = expectedTrajTerminal T g π x₀ := by
  rw [expectedCausalTerminal, causalTrajKernel_ofMarkov, expectedTrajTerminal]

end TrajectoryMeasures

end ProbabilityTheory
