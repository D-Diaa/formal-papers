module

public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import TauCeti.Probability.Cdf

/-!
# Inhomogeneous Markov Chains, Stochastic Dominance Comparison, and Hitting-Time Bounds

This module constructs time-inhomogeneous discrete-time Markov chains on an arbitrary measurable
state space `E` from an initial probability measure `μ₀` and a sequence of Markov transition
kernels `κ : ℕ → Kernel E E` via Ionescu–Tulcea trajectory measures (`Kernel.trajMeasure`),
establishes one-step and marginal propagation laws, proves both the standard and symmetric forms
of the Shen–Zabinsky inhomogeneous stochastic-dominance comparison theorem on measurable subsets
`S ⊆ ℝ`, transfers marginal stochastic dominance of almost-surely antitone processes to
extended-real and real expected first-passage times into `(-∞, y₀]`, and records non-vacuity and
monotonicity-sharpness witnesses.

## Main declarations

* `ProbabilityTheory.inhomogeneousTrajKernel`, `ProbabilityTheory.inhomogeneousChainMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_inhomogeneousChainMeasure`: Ionescu–Tulcea trajectory
  measure for time-inhomogeneous Markov kernels `κ : ℕ → Kernel E E`.
* `ProbabilityTheory.map_eval_zero_inhomogeneousChainMeasure`,
  `ProbabilityTheory.map_eval_pair_inhomogeneousChainMeasure`,
  `ProbabilityTheory.map_eval_succ_inhomogeneousChainMeasure`: marginal and transition laws.
* `ProbabilityTheory.ae_mem_inhomogeneousChainMeasure`,
  `ProbabilityTheory.ae_antitone_inhomogeneousChainMeasure`: almost-sure invariance in a
  measurable subset `S` and almost-sure antitonicity of trajectories on `ℝ`.
* `ProbabilityTheory.isStochasticallyDominated_bind_of_dominates_of_monotoneOn`,
  `ProbabilityTheory.isStochasticallyDominated_bind_of_dominates_of_monotoneOn_right`: one-step
  standard and symmetric mixture comparison on measurable `S ⊆ ℝ`.
* `ProbabilityTheory.isStochasticallyDominated_inhomogeneousChain_marginal`,
  `ProbabilityTheory.isStochasticallyDominated_inhomogeneousChain_marginal_right`: standard and
  symmetric inhomogeneous stochastic-dominance comparison at every step `k : ℕ`, with sublevel
  probability corollaries.
* `ProbabilityTheory.firstBelowTime`, `ProbabilityTheory.lintegral_firstBelowTime_eq_tsum_Ioi`,
  `ProbabilityTheory.lintegral_firstBelowTime_le_of_isStochasticallyDominated`,
  `ProbabilityTheory.one_add_lintegral_firstBelowTime_le_of_isStochasticallyDominated`: hitting-time
  tail series and stochastic-dominance transfer for almost-surely antitone processes.
* `ProbabilityTheory.exists_strict_inhomogeneousChain_dominance`,
  `ProbabilityTheory.exists_inhomogeneousChain_dominance_fails_without_monotoneOn`: non-vacuity
  and monotonicity-sharpness witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Preorder
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Time-Inhomogeneous Markov Chains via `Kernel.trajMeasure` -/

section InhomogeneousChain

variable {E : Type*} [MeasurableSpace E]

/-- History-indexed transition kernel for a time-inhomogeneous Markov chain `κ : ℕ → Kernel E E`,
depending on a finite trajectory `Finset.Iic n → E` solely through its terminal coordinate. -/
def inhomogeneousTrajKernel (κ : ℕ → Kernel E E) (n : ℕ) : Kernel (Finset.Iic n → E) E :=
  (κ n).comap (fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousTrajKernel`. -/
theorem inhomogeneousTrajKernel_def (κ : ℕ → Kernel E E) (n : ℕ) :
    inhomogeneousTrajKernel κ n =
      (κ n).comap (fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.inhomogeneousTrajKernel`. -/
@[simp, grind =]
theorem inhomogeneousTrajKernel_apply (κ : ℕ → Kernel E E) (n : ℕ) (x : Finset.Iic n → E) :
    inhomogeneousTrajKernel κ n x = κ n (x ⟨n, Finset.mem_Iic.2 le_rfl⟩) := (rfl)

/-- `ProbabilityTheory.inhomogeneousTrajKernel` is a Markov kernel whenever `κ n` is. -/
instance instIsMarkovKernelInhomogeneousTrajKernel (κ : ℕ → Kernel E E) (n : ℕ)
    [IsMarkovKernel (κ n)] : IsMarkovKernel (inhomogeneousTrajKernel κ n) := by
  rw [inhomogeneousTrajKernel_def]
  infer_instance

/-- Trajectory probability measure on `ℕ → E` for the time-inhomogeneous Markov chain initialized
at `μ₀` with step kernels `κ : ℕ → Kernel E E`. -/
def inhomogeneousChainMeasure (μ₀ : Measure E) (κ : ℕ → Kernel E E)
    [∀ n, IsMarkovKernel (κ n)] : Measure (ℕ → E) :=
  Kernel.trajMeasure μ₀ (inhomogeneousTrajKernel κ)

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousChainMeasure`. -/
theorem inhomogeneousChainMeasure_def (μ₀ : Measure E) (κ : ℕ → Kernel E E)
    [∀ n, IsMarkovKernel (κ n)] :
    inhomogeneousChainMeasure μ₀ κ = Kernel.trajMeasure μ₀ (inhomogeneousTrajKernel κ) := (rfl)

/-- `ProbabilityTheory.inhomogeneousChainMeasure` is a probability measure whenever `μ₀` is a
probability measure and each `κ n` is a Markov kernel. -/
theorem isProbabilityMeasure_inhomogeneousChainMeasure (μ₀ : Measure E)
    [IsProbabilityMeasure μ₀] (κ : ℕ → Kernel E E) [∀ n, IsMarkovKernel (κ n)] :
    IsProbabilityMeasure (inhomogeneousChainMeasure μ₀ κ) := by
  rw [inhomogeneousChainMeasure_def]
  infer_instance

/-- The time-`0` marginal of `inhomogeneousChainMeasure μ₀ κ` is `μ₀`. -/
@[simp]
theorem map_eval_zero_inhomogeneousChainMeasure (μ₀ : Measure E) (κ : ℕ → Kernel E E)
    [∀ n, IsMarkovKernel (κ n)] :
    (inhomogeneousChainMeasure μ₀ κ).map (fun ω : ℕ → E ↦ ω 0) = μ₀ := by
  let e : (Finset.Iic (0 : ℕ) → E) ≃ᵐ E := MeasurableEquiv.piUnique _
  have hpref : (inhomogeneousChainMeasure μ₀ κ).map (frestrictLe 0) = μ₀.map e.symm := by
    rw [inhomogeneousChainMeasure_def, Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  rw [show (fun ω : ℕ → E ↦ ω 0) = e ∘ frestrictLe 0 from funext fun _ ↦ rfl,
    ← Measure.map_map e.measurable (measurable_frestrictLe 0), hpref,
    Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

/-- Joint law of consecutive coordinates `(ω n, ω (n + 1))` under
`inhomogeneousChainMeasure μ₀ κ`. -/
theorem map_eval_pair_inhomogeneousChainMeasure (μ₀ : Measure E) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel E E) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomogeneousChainMeasure μ₀ κ).map (fun ω : ℕ → E ↦ (ω n, ω (n + 1))) =
      ((inhomogeneousChainMeasure μ₀ κ).map (fun ω : ℕ → E ↦ ω n)) ⊗ₘ (κ n) := by
  let P := inhomogeneousChainMeasure μ₀ κ
  let last : (Finset.Iic n → E) → E := fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩
  have hlast : Measurable last := measurable_pi_apply _
  have hcp : P.map (fun ω : ℕ → E ↦ (frestrictLe n ω, ω (n + 1))) =
      P.map (frestrictLe n) ⊗ₘ inhomogeneousTrajKernel κ n := by
    dsimp only [P]
    rw [inhomogeneousChainMeasure_def,
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
  have hpair_map : P.map (fun ω : ℕ → E ↦ (ω n, ω (n + 1))) =
      (P.map (fun ω : ℕ → E ↦ (frestrictLe n ω, ω (n + 1)))).map (Prod.map last id) := by
    rw [Measure.map_map (hlast.prodMap measurable_id)
      ((measurable_frestrictLe n).prodMk (measurable_pi_apply (X := fun _ ↦ E) (n + 1)))]
    rfl
  rw [hpair_map, hcp]
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_inhomogeneousChainMeasure μ₀ κ
  have _ : IsProbabilityMeasure (P.map (frestrictLe n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe n).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map (fun ω : ℕ → E ↦ ω n)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_apply (X := fun _ ↦ E) n).aemeasurable).mpr inferInstance
  ext s hs
  rw [Measure.map_apply (hlast.prodMap measurable_id) hs,
    Measure.compProd_apply ((hlast.prodMap measurable_id) hs),
    Measure.compProd_apply hs,
    show (fun ω : ℕ → E ↦ ω n) = last ∘ frestrictLe n from rfl,
    ← Measure.map_map hlast (measurable_frestrictLe n),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hlast]
  refine lintegral_congr fun x ↦ ?_
  rw [inhomogeneousTrajKernel_apply]
  congr 1

/-- One-step marginal propagation for `inhomogeneousChainMeasure`: the law at time `n + 1` is the
bind of the law at time `n` along `κ n`. -/
theorem map_eval_succ_inhomogeneousChainMeasure (μ₀ : Measure E) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel E E) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomogeneousChainMeasure μ₀ κ).map (fun ω : ℕ → E ↦ ω (n + 1)) =
      ((inhomogeneousChainMeasure μ₀ κ).map (fun ω : ℕ → E ↦ ω n)).bind (κ n) := by
  have _ : IsProbabilityMeasure (inhomogeneousChainMeasure μ₀ κ) :=
    isProbabilityMeasure_inhomogeneousChainMeasure μ₀ κ
  have _ : IsProbabilityMeasure ((inhomogeneousChainMeasure μ₀ κ).map (fun ω : ℕ → E ↦ ω n)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_apply (X := fun _ ↦ E) n).aemeasurable).mpr inferInstance
  have hcomp : (inhomogeneousChainMeasure μ₀ κ).map (fun ω : ℕ → E ↦ ω (n + 1)) =
      ((inhomogeneousChainMeasure μ₀ κ).map (fun ω : ℕ → E ↦ (ω n, ω (n + 1)))).map Prod.snd :=
    (Measure.map_map measurable_snd
      ((measurable_pi_apply (X := fun _ ↦ E) n).prodMk
        (measurable_pi_apply (X := fun _ ↦ E) (n + 1)))).symm
  rw [hcomp, map_eval_pair_inhomogeneousChainMeasure μ₀ κ n]
  exact Measure.snd_compProd _ _

/-- If `μ₀` is concentrated on a measurable set `S` and each kernel `κ n` maps points of `S` into
`S` almost surely, then almost every trajectory remains in `S` for all `n : ℕ`. -/
theorem ae_mem_inhomogeneousChainMeasure (μ₀ : Measure E) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel E E) [∀ n, IsMarkovKernel (κ n)] {S : Set E} (hS : MeasurableSet S)
    (hμ₀ : μ₀ Sᶜ = 0) (hκ : ∀ n, ∀ x ∈ S, κ n x Sᶜ = 0) :
    ∀ᵐ ω ∂inhomogeneousChainMeasure μ₀ κ, ∀ n : ℕ, ω n ∈ S := by
  let P := inhomogeneousChainMeasure μ₀ κ
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_inhomogeneousChainMeasure μ₀ κ
  refine ae_all_iff.mpr fun n ↦ ?_
  induction n with
  | zero =>
    have h0 : ∀ᵐ x ∂(P.map (fun ω : ℕ → E ↦ ω 0)), x ∈ S := by
      rw [map_eval_zero_inhomogeneousChainMeasure, ae_iff]
      exact hμ₀
    exact ae_of_ae_map (measurable_pi_apply (X := fun _ ↦ E) 0).aemeasurable h0
  | succ n ih =>
    have _ : IsProbabilityMeasure (P.map (fun ω : ℕ → E ↦ ω n)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply (X := fun _ ↦ E) n).aemeasurable).mpr inferInstance
    have hmem_n : ∀ᵐ x ∂(P.map (fun ω : ℕ → E ↦ ω n)), x ∈ S :=
      (ae_map_iff (measurable_pi_apply (X := fun _ ↦ E) n).aemeasurable hS).mpr ih
    have hpair : ∀ᵐ p ∂(P.map (fun ω : ℕ → E ↦ (ω n, ω (n + 1)))), p.2 ∈ S := by
      rw [map_eval_pair_inhomogeneousChainMeasure]
      refine Measure.ae_compProd_of_ae_ae (hS.preimage measurable_snd) ?_
      filter_upwards [hmem_n] with x hx
      rw [ae_iff]
      exact hκ n x hx
    exact (ae_map_iff ((measurable_pi_apply (X := fun _ ↦ E) n).prodMk
      (measurable_pi_apply (X := fun _ ↦ E) (n + 1))).aemeasurable
      (hS.preimage measurable_snd)).mp hpair

/-- If each transition kernel `κ n` satisfies `∀ᵐ y ∂κ n x, y ≤ x` for all `x ∈ S` (where `S` is
invariant), then almost every trajectory under `inhomogeneousChainMeasure μ₀ κ` on `ℝ` is
antitone (`Antitone`). -/
theorem ae_antitone_inhomogeneousChainMeasure (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel ℝ ℝ) [∀ n, IsMarkovKernel (κ n)] {S : Set ℝ} (hS : MeasurableSet S)
    (hμ₀ : μ₀ Sᶜ = 0) (hκS : ∀ n, ∀ x ∈ S, κ n x Sᶜ = 0)
    (hκle : ∀ n, ∀ x ∈ S, ∀ᵐ y ∂κ n x, y ≤ x) :
    ∀ᵐ ω ∂inhomogeneousChainMeasure μ₀ κ, Antitone ω := by
  let P := inhomogeneousChainMeasure μ₀ κ
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_inhomogeneousChainMeasure μ₀ κ
  have hmem := ae_mem_inhomogeneousChainMeasure μ₀ κ hS hμ₀ hκS
  refine (ae_all_iff.mpr fun n ↦ ?_).mono fun ω hω ↦ antitone_nat_of_succ_le hω
  have _ : IsProbabilityMeasure (P.map (fun ω : ℕ → ℝ ↦ ω n)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_apply (X := fun _ ↦ ℝ) n).aemeasurable).mpr inferInstance
  have hmem_n : ∀ᵐ x ∂(P.map (fun ω : ℕ → ℝ ↦ ω n)), x ∈ S :=
    (ae_map_iff (measurable_pi_apply (X := fun _ ↦ ℝ) n).aemeasurable hS).mpr
      (hmem.mono fun ω h ↦ h n)
  have hpair : ∀ᵐ p ∂(P.map (fun ω : ℕ → ℝ ↦ (ω n, ω (n + 1)))), p.2 ≤ p.1 := by
    rw [map_eval_pair_inhomogeneousChainMeasure]
    refine Measure.ae_compProd_of_ae_ae (measurableSet_le measurable_snd measurable_fst) ?_
    filter_upwards [hmem_n] with x hx
    exact hκle n x hx
  exact (ae_map_iff ((measurable_pi_apply (X := fun _ ↦ ℝ) n).prodMk
    (measurable_pi_apply (X := fun _ ↦ ℝ) (n + 1))).aemeasurable
    (measurableSet_le measurable_snd measurable_fst)).mp hpair

end InhomogeneousChain

/-! ### 2. One-Step and Inhomogeneous Stochastic Dominance Comparison -/

section DominanceComparison

private lemma isStochasticallyDominated_bind_of_pointwise {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] [Preorder F] {μ : Measure E} {κ₁ κ₂ : Kernel E F}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {S : Set E} (hμS : μ Sᶜ = 0)
    (hκ : ∀ x ∈ S, IsStochasticallyDominated (κ₁ x) (κ₂ x)) :
    IsStochasticallyDominated (μ.bind κ₁) (μ.bind κ₂) := by
  refine isStochasticallyDominated_iff.2 ⟨?_, fun U hU_meas hU_upper ↦ ?_⟩
  · rw [Measure.bind_apply MeasurableSet.univ κ₁.aemeasurable,
      Measure.bind_apply MeasurableSet.univ κ₂.aemeasurable]
    simp only [measure_univ, lintegral_one]
  · rw [Measure.bind_apply hU_meas κ₁.aemeasurable, Measure.bind_apply hU_meas κ₂.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_iff.2 hμS] with x hx
    exact (hκ x hx).measure_upperSet_le hU_meas hU_upper

/-- **One-step inhomogeneous kernel comparison (monotonicity on left kernel).** If
`IsStochasticallyDominated μ₁ μ₂` for finite Borel measures concentrated on a measurable set
`S ⊆ ℝ`, `κ₁` dominates `κ₂` pointwise on `S`, and `κ₁` is stochastically monotone on `S`, then
`IsStochasticallyDominated (μ₁.bind κ₁) (μ₂.bind κ₂)`. -/
theorem isStochasticallyDominated_bind_of_dominates_of_monotoneOn {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] (hμ : IsStochasticallyDominated μ₁ μ₂) {κ₁ κ₂ : Kernel ℝ ℝ}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {S : Set ℝ} (hS : MeasurableSet S)
    (hμ₁S : μ₁ Sᶜ = 0) (hμ₂S : μ₂ Sᶜ = 0)
    (hdom : ∀ z ∈ S, IsStochasticallyDominated (κ₁ z) (κ₂ z))
    (hmono : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≤ z₂ → IsStochasticallyDominated (κ₁ z₁) (κ₁ z₂)) :
    IsStochasticallyDominated (μ₁.bind κ₁) (μ₂.bind κ₂) :=
  (isStochasticallyDominated_bind_of_monotoneOn hμ hS hμ₁S hμ₂S hmono).trans
    (isStochasticallyDominated_bind_of_pointwise hμ₂S hdom)

/-- **One-step inhomogeneous kernel comparison (symmetric form, monotonicity on right kernel).** If
`IsStochasticallyDominated μ₁ μ₂` for finite Borel measures concentrated on a measurable set
`S ⊆ ℝ`, `κ₁` dominates `κ₂` pointwise on `S`, and `κ₂` is stochastically monotone on `S`, then
`IsStochasticallyDominated (μ₁.bind κ₁) (μ₂.bind κ₂)`. -/
theorem isStochasticallyDominated_bind_of_dominates_of_monotoneOn_right {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] (hμ : IsStochasticallyDominated μ₁ μ₂) {κ₁ κ₂ : Kernel ℝ ℝ}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {S : Set ℝ} (hS : MeasurableSet S)
    (hμ₁S : μ₁ Sᶜ = 0) (hμ₂S : μ₂ Sᶜ = 0)
    (hdom : ∀ z ∈ S, IsStochasticallyDominated (κ₁ z) (κ₂ z))
    (hmono : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≤ z₂ → IsStochasticallyDominated (κ₂ z₁) (κ₂ z₂)) :
    IsStochasticallyDominated (μ₁.bind κ₁) (μ₂.bind κ₂) :=
  (isStochasticallyDominated_bind_of_pointwise hμ₁S hdom).trans
    (isStochasticallyDominated_bind_of_monotoneOn hμ hS hμ₁S hμ₂S hmono)

/-- **Inhomogeneous stochastic-dominance comparison (standard form, Shen and Zabinsky 2005)** on a
measurable subset `S ⊆ ℝ`: if `μA₀` stochastically dominates `μB₀` (`P_A(Y_0 ≤ y) ≥ P_B(Y_0 ≤ y)`),
`κA k z` dominates `κB k z` for all `z ∈ S`, and `κA k` is stochastically monotone on `S`, then
the time-`k` marginals of `inhomogeneousChainMeasure` satisfy `IsStochasticallyDominated` for every
`k : ℕ`. -/
theorem isStochasticallyDominated_inhomogeneousChain_marginal {μA₀ μB₀ : Measure ℝ}
    [IsProbabilityMeasure μA₀] [IsProbabilityMeasure μB₀]
    {κA κB : ℕ → Kernel ℝ ℝ} [∀ n, IsMarkovKernel (κA n)] [∀ n, IsMarkovKernel (κB n)]
    {S : Set ℝ} (hS : MeasurableSet S)
    (hμA₀ : μA₀ Sᶜ = 0) (hμB₀ : μB₀ Sᶜ = 0)
    (hκAS : ∀ n, ∀ z ∈ S, κA n z Sᶜ = 0) (hκBS : ∀ n, ∀ z ∈ S, κB n z Sᶜ = 0)
    (hinit : IsStochasticallyDominated μA₀ μB₀)
    (hdom : ∀ n, ∀ z ∈ S, IsStochasticallyDominated (κA n z) (κB n z))
    (hmono : ∀ n, ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≤ z₂ →
      IsStochasticallyDominated (κA n z₁) (κA n z₂)) :
    ∀ k : ℕ, IsStochasticallyDominated
      ((inhomogeneousChainMeasure μA₀ κA).map fun ω ↦ ω k)
      ((inhomogeneousChainMeasure μB₀ κB).map fun ω ↦ ω k) := by
  let PA := inhomogeneousChainMeasure μA₀ κA
  let PB := inhomogeneousChainMeasure μB₀ κB
  have _ : IsProbabilityMeasure PA := isProbabilityMeasure_inhomogeneousChainMeasure μA₀ κA
  have _ : IsProbabilityMeasure PB := isProbabilityMeasure_inhomogeneousChainMeasure μB₀ κB
  have hmemA := ae_mem_inhomogeneousChainMeasure μA₀ κA hS hμA₀ hκAS
  have hmemB := ae_mem_inhomogeneousChainMeasure μB₀ κB hS hμB₀ hκBS
  intro k
  induction k with
  | zero =>
    simpa [PA, PB] using hinit
  | succ k ih =>
    rw [map_eval_succ_inhomogeneousChainMeasure, map_eval_succ_inhomogeneousChainMeasure]
    have _ : IsProbabilityMeasure (PA.map fun ω ↦ ω k) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply (X := fun _ ↦ ℝ) k).aemeasurable).mpr inferInstance
    have hAS : (PA.map fun ω ↦ ω k) Sᶜ = 0 := by
      rw [Measure.map_apply (measurable_pi_apply k) hS.compl]
      exact ae_iff.mp (hmemA.mono fun ω h ↦ by simpa using h k)
    have hBS : (PB.map fun ω ↦ ω k) Sᶜ = 0 := by
      rw [Measure.map_apply (measurable_pi_apply k) hS.compl]
      exact ae_iff.mp (hmemB.mono fun ω h ↦ by simpa using h k)
    exact isStochasticallyDominated_bind_of_dominates_of_monotoneOn ih hS hAS hBS (hdom k)
      (hmono k)

/-- **Inhomogeneous stochastic-dominance comparison (symmetric form, monotonicity on right chain
`κB`)** on a measurable subset `S ⊆ ℝ`: replacing stochastic monotonicity of `κA k` with stochastic
monotonicity of `κB k` on `S` yields the identical marginal dominance for every `k : ℕ`. -/
theorem isStochasticallyDominated_inhomogeneousChain_marginal_right {μA₀ μB₀ : Measure ℝ}
    [IsProbabilityMeasure μA₀] [IsProbabilityMeasure μB₀]
    {κA κB : ℕ → Kernel ℝ ℝ} [∀ n, IsMarkovKernel (κA n)] [∀ n, IsMarkovKernel (κB n)]
    {S : Set ℝ} (hS : MeasurableSet S)
    (hμA₀ : μA₀ Sᶜ = 0) (hμB₀ : μB₀ Sᶜ = 0)
    (hκAS : ∀ n, ∀ z ∈ S, κA n z Sᶜ = 0) (hκBS : ∀ n, ∀ z ∈ S, κB n z Sᶜ = 0)
    (hinit : IsStochasticallyDominated μA₀ μB₀)
    (hdom : ∀ n, ∀ z ∈ S, IsStochasticallyDominated (κA n z) (κB n z))
    (hmono : ∀ n, ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≤ z₂ →
      IsStochasticallyDominated (κB n z₁) (κB n z₂)) :
    ∀ k : ℕ, IsStochasticallyDominated
      ((inhomogeneousChainMeasure μA₀ κA).map fun ω ↦ ω k)
      ((inhomogeneousChainMeasure μB₀ κB).map fun ω ↦ ω k) := by
  let PA := inhomogeneousChainMeasure μA₀ κA
  let PB := inhomogeneousChainMeasure μB₀ κB
  have _ : IsProbabilityMeasure PA := isProbabilityMeasure_inhomogeneousChainMeasure μA₀ κA
  have _ : IsProbabilityMeasure PB := isProbabilityMeasure_inhomogeneousChainMeasure μB₀ κB
  have hmemA := ae_mem_inhomogeneousChainMeasure μA₀ κA hS hμA₀ hκAS
  have hmemB := ae_mem_inhomogeneousChainMeasure μB₀ κB hS hμB₀ hκBS
  intro k
  induction k with
  | zero =>
    simpa [PA, PB] using hinit
  | succ k ih =>
    rw [map_eval_succ_inhomogeneousChainMeasure, map_eval_succ_inhomogeneousChainMeasure]
    have _ : IsProbabilityMeasure (PA.map fun ω ↦ ω k) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply (X := fun _ ↦ ℝ) k).aemeasurable).mpr inferInstance
    have hAS : (PA.map fun ω ↦ ω k) Sᶜ = 0 := by
      rw [Measure.map_apply (measurable_pi_apply k) hS.compl]
      exact ae_iff.mp (hmemA.mono fun ω h ↦ by simpa using h k)
    have hBS : (PB.map fun ω ↦ ω k) Sᶜ = 0 := by
      rw [Measure.map_apply (measurable_pi_apply k) hS.compl]
      exact ae_iff.mp (hmemB.mono fun ω h ↦ by simpa using h k)
    exact isStochasticallyDominated_bind_of_dominates_of_monotoneOn_right ih hS hAS hBS (hdom k)
      (hmono k)

/-- Sublevel probability inequality extracted from marginal stochastic dominance:
`P_A {ω | ω k ≤ y} ≥ P_B {ω | ω k ≤ y}` (in `ℝ≥0∞`). -/
theorem measure_Iic_le_of_isStochasticallyDominated_marginal {P_A P_B : Measure (ℕ → ℝ)}
    [IsProbabilityMeasure P_A] [IsProbabilityMeasure P_B] {k : ℕ}
    (hdom : IsStochasticallyDominated (P_A.map fun ω ↦ ω k) (P_B.map fun ω ↦ ω k)) (y : ℝ) :
    P_B {ω | ω k ≤ y} ≤ P_A {ω | ω k ≤ y} := by
  have _ : IsProbabilityMeasure (P_A.map fun ω ↦ ω k) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_apply (X := fun _ ↦ ℝ) k).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P_B.map fun ω ↦ ω k) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_apply (X := fun _ ↦ ℝ) k).aemeasurable).mpr inferInstance
  have hcdf := (isStochasticallyDominated_iff_cdf_le _ _).mp hdom y
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def] at hcdf
  have hIic : (P_B.map fun ω ↦ ω k) (Set.Iic y) ≤ (P_A.map fun ω ↦ ω k) (Set.Iic y) :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hcdf
  rwa [Measure.map_apply (measurable_pi_apply k) measurableSet_Iic,
    Measure.map_apply (measurable_pi_apply k) measurableSet_Iic] at hIic

end DominanceComparison

/-! ### 3. Hitting-Time Dominance for Antitone Chains -/

section HittingDominance

/-- First hitting time `inf {n ≥ 0 | ω n ≤ y₀}` into the target sublevel set `(-∞, y₀]`, valued in
`WithTop ℕ` (`⊤` if never reached). -/
def firstBelowTime (y₀ : ℝ) (ω : ℕ → ℝ) : WithTop ℕ :=
  MeasureTheory.hittingAfter (fun n ω ↦ ω n) (Set.Iic y₀) 0 ω

/-- Definitional unfolding of `ProbabilityTheory.firstBelowTime`. -/
theorem firstBelowTime_def (y₀ : ℝ) (ω : ℕ → ℝ) :
    firstBelowTime y₀ ω = MeasureTheory.hittingAfter (fun n ω ↦ ω n) (Set.Iic y₀) 0 ω := (rfl)

/-- `ProbabilityTheory.firstBelowTime y₀` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_firstBelowTime (y₀ : ℝ) : Measurable (firstBelowTime y₀) :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) measurableSet_Iic).measurable'

private lemma lt_firstBelowTime_iff_of_antitone {y₀ : ℝ} {ω : ℕ → ℝ} (hω : Antitone ω)
    (k : ℕ) : (k : WithTop ℕ) < firstBelowTime y₀ ω ↔ y₀ < ω k := by
  constructor
  · intro hlt
    exact lt_of_not_ge (MeasureTheory.notMem_of_lt_hittingAfter hlt (Nat.zero_le k))
  · intro hlt
    rw [firstBelowTime_def, lt_iff_not_ge]
    intro hle
    have hne : hittingAfter (fun n ω ↦ ω n) (Set.Iic y₀) 0 ω ≠ ⊤ := fun h ↦ by simp [h] at hle
    have hmem : ω (hittingAfter (fun n ω ↦ ω n) (Set.Iic y₀) 0 ω).untopA ≤ y₀ :=
      MeasureTheory.hittingAfter_mem_set_of_ne_top hne
    have hjk : (hittingAfter (fun n ω ↦ ω n) (Set.Iic y₀) 0 ω).untopA ≤ k := by
      lift (hittingAfter (fun n ω ↦ ω n) (Set.Iic y₀) 0 ω) to ℕ using hne with j
      exact WithTop.coe_le_coe.mp hle
    exact (not_le_of_gt hlt) ((hω hjk).trans hmem)

/-- For any measure `P` on `ℕ → ℝ` supported on antitone paths, the extended expectation of
`firstBelowTime y₀` equals `∑' k : ℕ, (P.map (· k)) (Set.Ioi y₀)`. -/
theorem lintegral_firstBelowTime_eq_tsum_Ioi (P : Measure (ℕ → ℝ))
    (hae : ∀ᵐ ω ∂P, Antitone ω) (y₀ : ℝ) :
    ∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂P =
      ∑' k : ℕ, (P.map fun ω ↦ ω k) (Set.Ioi y₀) := by
  rw [MeasureTheory.lintegral_toENNReal_eq_tsum_measure_gt P (measurable_firstBelowTime y₀)]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply k) measurableSet_Ioi]
  refine measure_congr ?_
  filter_upwards [hae] with ω hω
  exact lt_firstBelowTime_iff_of_antitone hω k

/-- Transfer of marginal stochastic dominance to expected hitting times for almost-surely antitone
processes: if `P_A` stochastically dominates `P_B` at every time `k`, then the expected number of
steps until hitting `(-∞, y₀]` under `P_A` is at most that under `P_B`. -/
theorem lintegral_firstBelowTime_le_of_isStochasticallyDominated {P_A P_B : Measure (ℕ → ℝ)}
    (haeA : ∀ᵐ ω ∂P_A, Antitone ω) (haeB : ∀ᵐ ω ∂P_B, Antitone ω)
    (hdom : ∀ k : ℕ, IsStochasticallyDominated (P_A.map fun ω ↦ ω k) (P_B.map fun ω ↦ ω k))
    (y₀ : ℝ) :
    ∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂P_A ≤
      ∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂P_B := by
  rw [lintegral_firstBelowTime_eq_tsum_Ioi P_A haeA y₀,
    lintegral_firstBelowTime_eq_tsum_Ioi P_B haeB y₀]
  exact tsum_le_tsum fun k ↦
    (hdom k).measure_upperSet_le measurableSet_Ioi (IsUpperSet.Ioi y₀)

/-- Function-evaluation version (`1 + 𝔼[τ_{y₀}]`) of
`ProbabilityTheory.lintegral_firstBelowTime_le_of_isStochasticallyDominated`. -/
theorem one_add_lintegral_firstBelowTime_le_of_isStochasticallyDominated
    {P_A P_B : Measure (ℕ → ℝ)} (haeA : ∀ᵐ ω ∂P_A, Antitone ω) (haeB : ∀ᵐ ω ∂P_B, Antitone ω)
    (hdom : ∀ k : ℕ, IsStochasticallyDominated (P_A.map fun ω ↦ ω k) (P_B.map fun ω ↦ ω k))
    (y₀ : ℝ) :
    1 + ∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂P_A ≤
      1 + ∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂P_B :=
  add_le_add_right (lintegral_firstBelowTime_le_of_isStochasticallyDominated haeA haeB hdom y₀) 1

/-- Real-valued version of `one_add_lintegral_firstBelowTime_le_of_isStochasticallyDominated` when
the dominating-above chain `P_B` has finite expected hitting time. -/
theorem one_add_toReal_lintegral_firstBelowTime_le {P_A P_B : Measure (ℕ → ℝ)}
    (haeA : ∀ᵐ ω ∂P_A, Antitone ω) (haeB : ∀ᵐ ω ∂P_B, Antitone ω)
    (hdom : ∀ k : ℕ, IsStochasticallyDominated (P_A.map fun ω ↦ ω k) (P_B.map fun ω ↦ ω k))
    {y₀ : ℝ} (hfin : ∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂P_B ≠ ⊤) :
    1 + (∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂P_A).toReal ≤
      1 + (∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂P_B).toReal := by
  have hle := lintegral_firstBelowTime_le_of_isStochasticallyDominated haeA haeB hdom y₀
  linarith [ENNReal.toReal_mono hfin hle]

end HittingDominance

/-! ### 4. Non-Vacuity and Monotonicity-Sharpness Witnesses -/

section Witnesses

private noncomputable def deterministicStepKernel (g : ℝ → ℝ) (hg : Measurable g) :
    Kernel ℝ ℝ where
  toFun x := Measure.dirac (g x)
  measurable' := Measure.measurable_dirac.comp hg

private instance instIsMarkovKernelDeterministicStep (g : ℝ → ℝ) (hg : Measurable g) :
    IsMarkovKernel (deterministicStepKernel g hg) := ⟨fun z ↦ by
  change IsProbabilityMeasure (Measure.dirac (g z)); infer_instance⟩

private noncomputable def constTwoStateJumpKernel (p : ℝ) : Kernel ℝ ℝ where
  toFun z :=
    if z ≤ 0 then Measure.dirac 0
    else ENNReal.ofReal (1 - max 0 (min 1 p)) • Measure.dirac z +
      ENNReal.ofReal (max 0 (min 1 p)) • Measure.dirac 0
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [apply_ite (fun m : Measure ℝ ↦ m s)]
    refine Measurable.ite (measurableSet_Iic (a := (0 : ℝ))) measurable_const ?_
    have hfun : (fun z : ℝ ↦ ((ENNReal.ofReal (1 - max 0 (min 1 p)) • Measure.dirac z +
        ENNReal.ofReal (max 0 (min 1 p)) • Measure.dirac 0 : Measure ℝ) s)) =
        fun z ↦ ENNReal.ofReal (1 - max 0 (min 1 p)) * Measure.dirac z s +
          ENNReal.ofReal (max 0 (min 1 p)) * Measure.dirac 0 s := funext fun z ↦ by
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hfun]
    exact (measurable_const.mul ((Kernel.id).measurable_coe hs)).add measurable_const

private instance instIsMarkovKernelConstTwoStateJump (p : ℝ) :
    IsMarkovKernel (constTwoStateJumpKernel p) := ⟨fun z ↦ ⟨by
  change (if z ≤ 0 then Measure.dirac (0 : ℝ)
    else ENNReal.ofReal (1 - max 0 (min 1 p)) • Measure.dirac z +
      ENNReal.ofReal (max 0 (min 1 p)) • Measure.dirac 0) univ = 1
  split_ifs with hz
  · simp
  · set q := max (0 : ℝ) (min 1 p)
    have hq0 : 0 ≤ q := le_max_left _ _
    have hq1 : q ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel, ENNReal.ofReal_one]⟩⟩

/-- Positive non-vacuity witness on `{0, 1}`: an inhomogeneous chain `A` jumping to `0` from `1`
with probability `1/2` strictly dominates a chain `B` jumping to `0` from `1` with probability `1/4`
at every step `k ≥ 1`, and has strictly distinct time-`1` marginal. -/
theorem exists_strict_inhomogeneousChain_dominance :
    ∃ (μ₀ : Measure ℝ) (κA κB : ℕ → Kernel ℝ ℝ),
      IsProbabilityMeasure μ₀ ∧ (∀ n, IsMarkovKernel (κA n)) ∧ (∀ n, IsMarkovKernel (κB n)) ∧
      ∀ [∀ n, IsMarkovKernel (κA n)] [∀ n, IsMarkovKernel (κB n)],
      (∀ k, IsStochasticallyDominated
        ((inhomogeneousChainMeasure μ₀ κA).map fun ω ↦ ω k)
        ((inhomogeneousChainMeasure μ₀ κB).map fun ω ↦ ω k)) ∧
      ((inhomogeneousChainMeasure μ₀ κA).map fun ω ↦ ω 1) ≠
        ((inhomogeneousChainMeasure μ₀ κB).map fun ω ↦ ω 1) := by
  let μ₀ : Measure ℝ := Measure.dirac 1
  let κA : ℕ → Kernel ℝ ℝ := fun _ ↦ constTwoStateJumpKernel (1 / 2)
  let κB : ℕ → Kernel ℝ ℝ := fun _ ↦ constTwoStateJumpKernel (1 / 4)
  refine ⟨μ₀, κA, κB, inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, ?_⟩
  intro _ _
  refine ⟨?_, ?_⟩
  · refine isStochasticallyDominated_inhomogeneousChain_marginal (S := ({0, 1} : Set ℝ))
      ((measurableSet_singleton (1 : ℝ)).insert (0 : ℝ)) ?_ ?_ ?_ ?_
      (IsStochasticallyDominated.refl μ₀) ?_ ?_
    · simp [μ₀]
    · simp [μ₀]
    · intro n z hz
      rcases hz with rfl | rfl
      · simp [κA, constTwoStateJumpKernel]
      · dsimp only [κA]
        change (if (1 : ℝ) ≤ 0 then Measure.dirac (0 : ℝ)
          else ENNReal.ofReal (1 - max 0 (min 1 (1 / 2))) • Measure.dirac 1 +
            ENNReal.ofReal (max 0 (min 1 (1 / 2))) • Measure.dirac 0) ({0, 1}ᶜ) = 0
        simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, add_apply, smul_apply,
          smul_eq_mul]
        simp [Measure.dirac_apply' _ ((measurableSet_singleton (1 : ℝ)).insert 0).compl]
    · intro n z hz
      rcases hz with rfl | rfl
      · simp [κB, constTwoStateJumpKernel]
      · dsimp only [κB]
        change (if (1 : ℝ) ≤ 0 then Measure.dirac (0 : ℝ)
          else ENNReal.ofReal (1 - max 0 (min 1 (1 / 4))) • Measure.dirac 1 +
            ENNReal.ofReal (max 0 (min 1 (1 / 4))) • Measure.dirac 0) ({0, 1}ᶜ) = 0
        simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, add_apply, smul_apply,
          smul_eq_mul]
        simp [Measure.dirac_apply' _ ((measurableSet_singleton (1 : ℝ)).insert 0).compl]
    · intro n z hz
      rcases hz with rfl | rfl
      · simp [κA, κB, constTwoStateJumpKernel]
      · rw [isStochasticallyDominated_iff_Ioi_le]
        intro x
        dsimp only [κA, κB]
        simp only [constTwoStateJumpKernel, Kernel.coe_mk, show ¬ ((1 : ℝ) ≤ 0) by norm_num,
          ↓reduceIte, add_apply, smul_apply, smul_eq_mul]
        by_cases hx1 : x < 1
        · by_cases hx0 : x < 0
          · have h1 : (1 : ℝ) ∈ Set.Ioi x := hx1
            have h0 : (0 : ℝ) ∈ Set.Ioi x := hx0
            simp only [Measure.dirac_apply' _ measurableSet_Ioi, indicator_of_mem h1,
              indicator_of_mem h0, Pi.one_apply, mul_one]
            norm_num
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
          · have h1 : (1 : ℝ) ∈ Set.Ioi x := hx1
            have h0 : (0 : ℝ) ∉ Set.Ioi x := hx0
            simp only [Measure.dirac_apply' _ measurableSet_Ioi, indicator_of_mem h1,
              indicator_of_notMem h0, Pi.one_apply, mul_one, mul_zero, add_zero]
            exact ENNReal.ofReal_le_ofReal (by norm_num)
        · have h1 : (1 : ℝ) ∉ Set.Ioi x := hx1
          have h0 : (0 : ℝ) ∉ Set.Ioi x := fun h ↦ hx1 (lt_trans h zero_lt_one)
          simp [Measure.dirac_apply' _ measurableSet_Ioi, h1, h0]
    · intro n z₁ hz₁ z₂ hz₂ hle
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
      · exact IsStochasticallyDominated.refl _
      · rw [isStochasticallyDominated_iff_Ioi_le]
        intro x
        dsimp only [κA]
        simp only [constTwoStateJumpKernel, Kernel.coe_mk, show (0 : ℝ) ≤ 0 by norm_num,
          show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, add_apply, smul_apply, smul_eq_mul]
        by_cases hx0 : (0 : ℝ) ∈ Set.Ioi x
        · have hx1 : (1 : ℝ) ∈ Set.Ioi x := lt_trans hx0 zero_lt_one
          rw [Measure.dirac_apply_of_mem hx0, Measure.dirac_apply_of_mem hx1, mul_one, mul_one,
            ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ _) (by norm_num : (0 : ℝ) ≤ _)]
          norm_num
        · simp [Measure.dirac_apply' _ measurableSet_Ioi, hx0]
      · linarith
      · exact IsStochasticallyDominated.refl _
  · intro heq
    have h1 := congrArg (fun m : Measure ℝ ↦ m ({0} : Set ℝ)) heq
    rw [map_eval_succ_inhomogeneousChainMeasure, map_eval_succ_inhomogeneousChainMeasure,
      map_eval_zero_inhomogeneousChainMeasure, map_eval_zero_inhomogeneousChainMeasure] at h1
    dsimp only [μ₀, κA, κB] at h1
    rw [Measure.dirac_bind (by fun_prop), Measure.dirac_bind (by fun_prop)] at h1
    change (constTwoStateJumpKernel (1 / 2) 1) {0} =
      (constTwoStateJumpKernel (1 / 4) 1) {0} at h1
    simp only [constTwoStateJumpKernel, Kernel.coe_mk, show ¬ ((1 : ℝ) ≤ 0) by norm_num,
      ↓reduceIte, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))] at h1
    have h0mem : (0 : ℝ) ∈ ({0} : Set ℝ) := rfl
    have h1not : (1 : ℝ) ∉ ({0} : Set ℝ) := by norm_num
    simp only [indicator_of_mem h0mem, indicator_of_notMem h1not, Pi.one_apply,
      mul_zero, zero_add, mul_one] at h1
    have hreal := congrArg ENNReal.toReal h1
    norm_num at hreal

/-- Sharpness witness for stochastic monotonicity in inhomogeneous chain comparison: if neither
`κA` nor `κB` is stochastically monotone on `S`, then `IsStochasticallyDominated μA₀ μB₀` and
`∀ z ∈ S, IsStochasticallyDominated (κA n z) (κB n z)` can hold at every step while time-`1`
marginal stochastic dominance fails. -/
theorem exists_inhomogeneousChain_dominance_fails_without_monotoneOn :
    ∃ (μA₀ μB₀ : Measure ℝ) (κA κB : ℕ → Kernel ℝ ℝ),
      IsProbabilityMeasure μA₀ ∧ IsProbabilityMeasure μB₀ ∧
      (∀ n, IsMarkovKernel (κA n)) ∧ (∀ n, IsMarkovKernel (κB n)) ∧
      IsStochasticallyDominated μA₀ μB₀ ∧
      (∀ n z, IsStochasticallyDominated (κA n z) (κB n z)) ∧
      ∀ [∀ n, IsMarkovKernel (κA n)] [∀ n, IsMarkovKernel (κB n)],
      ¬ IsStochasticallyDominated
        ((inhomogeneousChainMeasure μA₀ κA).map fun ω ↦ ω 1)
        ((inhomogeneousChainMeasure μB₀ κB).map fun ω ↦ ω 1) := by
  let μA₀ : Measure ℝ := Measure.dirac 0
  let μB₀ : Measure ℝ := Measure.dirac 1
  let g : ℝ → ℝ := fun z ↦ if z ≤ 0 then 2 else 0
  have hg : Measurable g := Measurable.ite measurableSet_Iic measurable_const measurable_const
  let κ : ℕ → Kernel ℝ ℝ := fun _ ↦ deterministicStepKernel g hg
  refine ⟨μA₀, μB₀, κ, κ, inferInstance, inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, ?_, ?_, ?_⟩
  · rw [isStochasticallyDominated_iff_Ioi_le]
    intro x
    by_cases hx0 : x < 0
    · simp [μA₀, μB₀, hx0, hx0.trans zero_lt_one]
    · by_cases hx1 : x < 1
      · simp [μA₀, μB₀, hx0, hx1]
      · simp [μA₀, μB₀, hx0, hx1]
  · intro _ z
    exact IsStochasticallyDominated.refl _
  · intro _ _ hdom
    have h1 := hdom.measure_upperSet_le (measurableSet_Ioi (a := (1 : ℝ))) (IsUpperSet.Ioi 1)
    have hmapA : ((inhomogeneousChainMeasure μA₀ κ).map fun ω ↦ ω 1) = Measure.dirac 2 := by
      rw [map_eval_succ_inhomogeneousChainMeasure, map_eval_zero_inhomogeneousChainMeasure]
      change (Measure.dirac (0 : ℝ)).bind (Measure.dirac ∘ g) = Measure.dirac 2
      exact (Measure.dirac_bind (Measure.measurable_dirac.comp hg) 0).trans (by simp [g])
    have hmapB : ((inhomogeneousChainMeasure μB₀ κ).map fun ω ↦ ω 1) = Measure.dirac 0 := by
      rw [map_eval_succ_inhomogeneousChainMeasure, map_eval_zero_inhomogeneousChainMeasure]
      change (Measure.dirac (1 : ℝ)).bind (Measure.dirac ∘ g) = Measure.dirac 0
      exact (Measure.dirac_bind (Measure.measurable_dirac.comp hg) 1).trans
        (by simp [g]; norm_num)
    rw [hmapA, hmapB, Measure.dirac_apply_of_mem (by norm_num : (2 : ℝ) ∈ Set.Ioi (1 : ℝ)),
      Measure.dirac_apply' (0 : ℝ) measurableSet_Ioi,
      indicator_of_notMem (by norm_num : (0 : ℝ) ∉ Set.Ioi (1 : ℝ))] at h1
    exact absurd h1 (by norm_num)

end Witnesses

end ProbabilityTheory
